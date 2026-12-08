import { randomBytes } from 'node:crypto';
import { createServer, request as httpRequest } from 'node:http';
import { connect, type AddressInfo } from 'node:net';
import { existsSync } from 'node:fs';
import { mkdtemp, readFile, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { Effect, Result, Scope, Semaphore } from 'effect';
import { afterEach, describe, expect, it } from 'vitest';
import { startDevServer } from '@loro-dev/sqlite-riverrun';
import { RepoRpcError } from '@loro-dev/loro-repo-client';
import type { PayloadProtectionProvider } from '@loro-dev/streams-crdt';
import { Bytes, type DeviceKeySigner } from '@lody/e2ee-core/protocol';
import { makeStreamsUpdateBinding } from '@lody/e2ee-core/adapters/loro-streams';
import { makeRoostTestLedger } from '../../../../packages/e2ee-core/test/ledger-devices';
import { wasmP384Key } from '../../../../packages/e2ee-core/src/internal/crypto/pq-signature-wasm';
import { Identity, StoreError } from '@loro-dev/roost';
import { RoostNativeClient } from '@loro-dev/roost-node';
import {
  getLoroSessionHistoryStreamId,
  getMachineRoomId,
  getSessionRoomId,
  MACHINE_PROTOCOL_CAPABILITIES,
  RoostCloudHistoryTransportError,
  SESSION_HISTORY_PROTOCOL_VERSION,
  type MachineId,
  type MachineMeta,
  type SessionHistoryInput,
  type SessionId,
  type WorkspaceId,
} from '@lody/shared';
import { encryptedRoostHistoryRoom } from '@lody/shared/workspace-streams-content';
import {
  connectNativeRepo,
  existingNativeRepoConnection,
  nativeNamespaceRemote,
  nativeRepoDataDir,
  nativeSupportsRoost,
  setNativeNamespaceCloudSynced,
  setNativeNamespaceReceiveHalted,
  setNativeNamespaceRemote,
  withNativeRoostRoute,
  type NativeRoostRepoClient,
} from '@lody/shared/node/native-repo';
import {
  attachNativeCloudWorkspace,
  NATIVE_CLOUD_REMOTE_ID,
} from '@lody/shared/node/native-cloud-workspace';
import {
  attachNativeEncryptedWorkspace,
  finishNativeWipe,
  NATIVE_CONTENT_REMOTE_ID,
  nativeLocalIdentities,
  nativePendingWipeMarker,
} from '@lody/shared/node/native-encrypted-workspace';
import { createCloudStreamsTokenPort } from '@/lib/cloud-cli-port';
import { createCommandSessionHistoryFactory, type AuthContext } from '@/lib/command-runtime';
import { LoroDocumentManager, SessionDocument } from '@/lib/loro/doc';
import { applyLocalPlatformEnv } from '@/lib/cli-platform';
import { getDefaultLogger, type Logger } from '@/utils/logger';
import { bindTestPresenceApplication } from '../../tests/presence-application-fixture';
import {
  RepoRoostNativeClient,
  createNativeRoostFetchOlderHistory,
  createNativeRoostSessionBackendFactory,
  createNativeRoostSessionServices,
  guardRemoteEncryptedNativeRoostServices,
} from './roost-native-repo-adapter';
import { describeRoostHistoryFailure } from './roost-history-diagnostics';
import { createRoostNodeSessionServicesForLease } from './roost-node-session';
import { encodeRoostContentText } from './roost-history-port';
import { RoostStreamsSyncLegacy } from './roost-streams-sync';
import { RoostRemoteReadSyncLegacy, roostRemoteLocalStreamId } from './roost-remote-read-sync';
import { createDaemonRemoteRoostSessionHistoryFactory } from './roost-remote-session';
import {
  createSessionBackend,
  routeRemoteOwnedSessionHistory,
  type SessionBackendFactory,
} from './session-backend';

const hostScript = fileURLToPath(
  new URL('../../../../packages/shared/tests/fixtures/native-repo-host.mjs', import.meta.url)
);
const launcher = () => ({ command: process.execPath, args: [hostScript] });

const silentLogger = (): Logger => ({
  info: () => {},
  warn: () => {},
  error: () => {},
  success: () => {},
  debug: () => {},
  trace: () => {},
  setLevel: () => {},
  setDebug: () => {},
  child: () => silentLogger(),
  close: async () => {},
});

const cleanups: Array<() => Promise<unknown>> = [];
let activePresence: ReturnType<typeof bindTestPresenceApplication> | null = null;
function ensureTestPresence(logger: Logger): void {
  if (activePresence) return;
  activePresence = bindTestPresenceApplication(logger);
}
afterEach(async () => {
  while (cleanups.length > 0) {
    await cleanups.pop()!().catch(() => undefined);
  }
  if (activePresence) {
    const presence = activePresence;
    activePresence = null;
    await presence.closeLegacy().catch(() => undefined);
  }
});

async function readHostPid(dataDir: string): Promise<number> {
  const raw = JSON.parse(await readFile(join(dataDir, 'engine.json'), 'utf8')) as { pid: number };
  return raw.pid;
}

const namespaceFilePath = (dataDir: string, workspaceId: string): string =>
  join(dataDir, 'namespaces', `ns_${Buffer.from(workspaceId).toString('hex')}.sqlite3`);

async function openRealNativeHost(tag: string): Promise<{
  readonly dataDir: string;
  readonly client: NativeRoostRepoClient;
  readonly close: () => Promise<void>;
}> {
  const dataDir = await mkdtemp(join(tmpdir(), `lody-roost-native-${tag}-`));
  const connection = await connectNativeRepo({ dataDir, launcher });
  let closed = false;
  const close = async () => {
    if (closed) return;
    closed = true;
    const pid = await readHostPid(dataDir).catch(() => undefined);
    await connection.close().catch(() => undefined);
    if (pid) {
      try {
        process.kill(pid, 'SIGTERM');
      } catch {}
    }
    await rm(dataDir, { recursive: true, force: true }).catch(() => undefined);
  };
  cleanups.push(close);
  expect(await nativeSupportsRoost(connection.client)).toBe(true);
  return { dataDir, client: connection.client as NativeRoostRepoClient, close };
}

async function startRealStreamsServer(buckets: readonly string[]) {
  const dir = await mkdtemp(join(tmpdir(), 'lody-roost-riverrun-'));
  const dbPath = join(dir, 'riverrun.sqlite');
  const server = await startDevServer({
    host: '127.0.0.1',
    port: 0,
    dbPath,
    protocol: 'http1',
  });
  let closed = false;
  const closeServer = async () => {
    if (closed) return;
    closed = true;
    await server.close();
  };
  cleanups.push(() => rm(dir, { recursive: true, force: true }));
  cleanups.push(closeServer);
  for (const bucket of buckets) {
    const res = await fetch(`${server.baseUrl}/ds/${bucket}`, { method: 'PUT' });
    expect(res.ok || res.status === 409).toBe(true);
  }
  return { baseUrl: server.baseUrl as string, dbPath, closeServer };
}

async function startRecordingProxy(targetBaseUrl: string) {
  const upstream = new URL(targetBaseUrl);
  const paths: string[] = [];
  const server = createServer((req, res) => {
    paths.push(`${req.method ?? 'GET'} ${req.url ?? '/'}`);
    const forward = httpRequest(
      {
        host: upstream.hostname,
        port: upstream.port,
        method: req.method,
        path: req.url,
        headers: req.headers,
      },
      (reply) => {
        res.writeHead(reply.statusCode ?? 502, reply.headers);
        reply.pipe(res);
      }
    );
    forward.on('error', () => res.destroy());
    req.pipe(forward);
  });
  server.on('upgrade', (req, socket, head) => {
    paths.push(`WS ${req.url ?? '/'}`);
    const upstreamSocket = connect(Number(upstream.port), upstream.hostname, () => {
      const lines = [`${req.method} ${req.url} HTTP/${req.httpVersion}`];
      for (let i = 0; i < req.rawHeaders.length; i += 2) {
        lines.push(`${req.rawHeaders[i]}: ${req.rawHeaders[i + 1]}`);
      }
      upstreamSocket.write(`${lines.join('\r\n')}\r\n\r\n`);
      if (head.length > 0) upstreamSocket.write(head);
      upstreamSocket.pipe(socket);
      socket.pipe(upstreamSocket);
    });
    upstreamSocket.on('error', () => socket.destroy());
    socket.on('error', () => upstreamSocket.destroy());
  });
  await new Promise<void>((resolve) => server.listen(0, '127.0.0.1', resolve));
  cleanups.push(
    () =>
      new Promise<void>((resolve) => {
        server.close(() => resolve());
        server.closeAllConnections();
      })
  );
  return {
    baseUrl: `http://127.0.0.1:${(server.address() as AddressInfo).port}`,
    paths,
  };
}

/** Opens a real LoroDocumentManager backed by an isolated temp LODY_DATA_DIR. */
async function openRealManager(
  workspaceId: WorkspaceId,
  options?: { readonly sessionHistoryFactory?: SessionBackendFactory }
): Promise<{ readonly manager: LoroDocumentManager }> {
  const prevEnv = { ...process.env };
  const tempDir = await mkdtemp(join(tmpdir(), 'lody-roost-docmgr-'));
  const logger = silentLogger();
  ensureTestPresence(logger);
  delete process.env.LODY_NATIVE_WORKSPACE_META;
  delete process.env.LODY_NATIVE_E2EE;
  process.env.LODY_PLATFORM = 'local';
  process.env.LODY_DATA_DIR = join(tempDir, '.lody-oss');
  applyLocalPlatformEnv();

  let manager: LoroDocumentManager | undefined;
  cleanups.push(async () => {
    if (manager) await manager.cleanUp({ fast: false, preserveSessionStatus: true });
    await rm(tempDir, { recursive: true, force: true });
  });

  try {
    manager = await LoroDocumentManager.create(workspaceId, 'user-real-test', logger, {
      attachRemoteOnCreate: false,
      attachCloudEphemeralSinks: false,
      streamsTokens: null,
      cloudBilling: null,
      sessionHistoryFactory: options?.sessionHistoryFactory,
    });
    return { manager };
  } finally {
    process.env = prevEnv;
  }
}

const canonicalJson = (value: unknown): string => encodeRoostContentText(value);

async function waitForCondition(
  predicate: () => boolean | Promise<boolean>,
  timeoutMs = 15_000
): Promise<void> {
  const deadline = Date.now() + timeoutMs;
  while (Date.now() < deadline) {
    if (await predicate()) return;
    await new Promise((resolve) => setTimeout(resolve, 25));
  }
  throw new Error(`Timed out after ${timeoutMs}ms waiting for condition`);
}

function fillSeed(n: number): Uint8Array {
  const out = new Uint8Array(32).fill(n > 255 ? 0xa5 : n);
  if (n > 255) new DataView(out.buffer).setUint32(0, n);
  return out;
}

describe('Slice 1 zero-mock native Roost adapter (real NAPI host + real LoroDocumentManager/SessionDocument + real sqlite-riverrun + real E2EE)', () => {
  it('covers primitives, raw_json readValue/readText on literal $bytes/$esc, >1001 index pagination, diagnostics, and real SessionDocument RoostSessionBackend lifecycle', async () => {
    const host = await openRealNativeHost('primitives');
    const workspaceId = 'ws-native-prim' as WorkspaceId;
    const sessionId = 'session-prim-1' as SessionId;
    const streamId = getLoroSessionHistoryStreamId(workspaceId, sessionId);
    const seed = new Uint8Array(32).fill(0x21);
    const adapter = new RepoRoostNativeClient(host.client, workspaceId, seed);
    cleanups.push(() => adapter.closeAsync());

    const withRoost = withNativeRoostRoute(workspaceId, [], true);
    expect(withRoost).toEqual([
      {
        kind: 'roost_stream',
        stripPrefix: `${workspaceId}:sh:`,
        streamId: `${workspaceId}:sh:{rest}`,
        rejectRestContains: ':',
      },
    ]);
    expect(withNativeRoostRoute(workspaceId, withRoost, false)).toEqual([]);

    const events: Array<{ cursor: bigint | null; indexChange: boolean }> = [];
    const unsub = adapter.onChanges(streamId, (cursor, indexChange) => {
      events.push({ cursor, indexChange });
    });
    cleanups.push(async () => unsub());

    const stream = adapter.stream(streamId);
    const onceKey = new TextEncoder().encode('atomic-once-key-1');
    const onceContent = JSON.stringify({
      msg: 'first-turn',
      literalBytes: { $bytes: 'not-binary-sentinel' },
      literalEsc: { $esc: 'not-escape-sentinel' },
      escapedWrapper: { $esc: { $esc: 'raw-escaped-text-payload' } },
      bigIntLike: '9007199254740993',
    });
    const firstCreate = await stream.createOnce(onceKey, [], onceContent);
    expect(firstCreate.created).toBe(true);
    await waitForCondition(() => events.some((e) => e.cursor !== null && e.cursor >= 1n));

    const replayCreate = await stream.createOnce(onceKey, [], onceContent);
    expect(replayCreate.created).toBe(false);
    expect(Buffer.from(replayCreate.turnId).toString('hex')).toBe(
      Buffer.from(firstCreate.turnId).toString('hex')
    );
    await expect(
      stream.createOnce(onceKey, [], JSON.stringify({ msg: 'conflicting-content' }))
    ).rejects.toSatisfy((err: unknown) => err instanceof StoreError && err.code === 'conflict');

    const rawBytesField = await stream.readValue(firstCreate.turnId, [{ key: 'literalBytes' }]);
    expect(JSON.parse(rawBytesField.contentJson)).toEqual({ $bytes: 'not-binary-sentinel' });
    const rawEscField = await stream.readValue(firstCreate.turnId, [{ key: 'literalEsc' }]);
    expect(JSON.parse(rawEscField.contentJson)).toEqual({ $esc: 'not-escape-sentinel' });
    const rawEscText = await stream.readText(
      firstCreate.turnId,
      [{ key: 'literalEsc' }, { key: '$esc' }],
      0n,
      BigInt('not-escape-sentinel'.length)
    );
    expect(rawEscText.text).toBe('not-escape-sentinel');
    const rawNestedEscText = await stream.readText(
      firstCreate.turnId,
      [{ key: 'escapedWrapper' }, { key: '$esc' }, { key: '$esc' }],
      0n,
      BigInt('raw-escaped-text-payload'.length)
    );
    expect(rawNestedEscText.text).toBe('raw-escaped-text-payload');

    expect((await stream.exportUpdates(firstCreate.turnId, 0n, 0n)).byteLength).toBe(0);

    const totalKeys = 1050;
    const indexPuts = Array.from({ length: totalKeys }, (_, i) => ({
      table: 'lody_test_idx',
      key: new TextEncoder().encode(`k-${String(i).padStart(4, '0')}`),
      value: new TextEncoder().encode(`v-${i}`),
    }));
    await stream.writeBatch([], { indexPuts: indexPuts.slice(0, 600) });
    await stream.writeBatch([], { indexPuts: indexPuts.slice(600) });
    const fwd = await stream.scanIndex('lody_test_idx', new Uint8Array(), BigInt(totalKeys + 10));
    expect(fwd).toHaveLength(totalKeys);
    expect(new TextDecoder().decode(fwd[0]!.key)).toBe('k-0000');
    expect(new TextDecoder().decode(fwd.at(-1)!.key)).toBe('k-1049');
    const rev = await stream.scanIndexReverse('lody_test_idx', null, BigInt(totalKeys + 10));
    expect(rev).toHaveLength(totalKeys);
    expect(new TextDecoder().decode(rev[0]!.key)).toBe('k-1049');
    expect(new TextDecoder().decode(rev.at(-1)!.key)).toBe('k-0000');
    const atomicRead = await stream.readIndex(
      indexPuts.slice(0, 1001).map(({ table, key }) => ({ table, key }))
    );
    expect(atomicRead).toHaveLength(1001);
    expect(new TextDecoder().decode(atomicRead[1000]!)).toBe('v-1000');

    await expect(stream.writeBatch([], { expectedEventCursor: 999_999n })).rejects.toSatisfy(
      (err: unknown) => {
        if (!(err instanceof StoreError) || err.code !== 'stale') return false;
        const desc = describeRoostHistoryFailure(err, { stage: 'write', sessionId });
        return typeof desc === 'string' && desc.includes('code=stale');
      }
    );
    await expect(stream.readTurnHeader(new Uint8Array(15))).rejects.toSatisfy((err: unknown) => {
      if (!(err instanceof StoreError) || err.code !== 'invalid') return false;
      const desc = describeRoostHistoryFailure(err, { stage: 'read', sessionId });
      return typeof desc === 'string' && desc.includes('code=invalid');
    });
    expect(
      describeRoostHistoryFailure(new RepoRpcError('storage', 'disk full'), {
        stage: 'read',
        sessionId,
      })
    ).toContain('code=storage');

    const factory = createNativeRoostSessionBackendFactory(() => ({
      client: host.client,
      workspaceId,
      adapter,
    }));
    const { manager } = await openRealManager(workspaceId, { sessionHistoryFactory: factory });
    const realSessionId = await manager.createSession('machine-local', 'builtin', 'claude');
    const realSessionDoc = await manager.getOrCreateSessionDoc(realSessionId, {
      skipAutoRead: true,
    });
    const backend = await factory(realSessionDoc, { historyBackend: 'roost' });
    cleanups.push(async () => backend.dispose?.());
    await backend.initialize({ skipAutoRead: true });
    await backend.appendUserTurn({
      id: 'u1',
      role: 'user',
      timestamp: '2026-12-07T00:00:00.000Z',
      status: 'pending',
      items: [{ type: 'text', text: 'hello real session doc' }],
      fileDiff: [],
    });
    await backend.openAssistantTurn({
      turnId: 'a1',
      userTurnId: 'u1',
      timestamp: '2026-12-07T00:00:01.000Z',
    });
    await backend.applyAgentBatch({
      targetAssistantEntryId: 'a1',
      entryBound: true,
      contents: [{ type: 'text', text: 'world real session doc' }],
    });
    await backend.applyHistoryAction({
      kind: 'finish-assistant',
      turnId: 'a1',
      endedAt: 1700000001500,
    });
    const replaced = await backend.replaceEditableTail({
      expectedUserTurnId: 'u1',
      expectedForkTurnId: undefined,
      operationId: 'op-local-edit',
      replacement: {
        id: 'u1-edited',
        role: 'user',
        timestamp: '2026-12-07T00:00:02.000Z',
        status: 'pending',
        items: [{ type: 'text', text: 'edited real session doc' }],
        fileDiff: [],
      },
    });
    expect(replaced.status).toBe('accepted');
    expect((await backend.readHistory()).map((r) => r.id)).toEqual(['u1-edited']);

    let writeAllowed = false;
    const rawServices = await createNativeRoostSessionServices(realSessionDoc, {
      client: host.client,
      workspaceId,
      adapter,
    });
    cleanups.push(async () => rawServices.dispose?.());
    const guarded = guardRemoteEncryptedNativeRoostServices(rawServices, async () => {
      if (!writeAllowed) throw new Error('remote_encrypted_write_denied');
    });
    const snap = await guarded.sessionData.snapshots.capture();
    await expect(guarded.sessionData.snapshots.copyFrom(snap, [])).rejects.toThrow(
      'remote_encrypted_write_denied'
    );
    await expect(
      guarded.sessionData.commands.appendTurn({
        id: 'blocked-turn',
        role: 'user',
        timestamp: '2026-12-07T00:00:03.000Z',
        status: 'pending',
        items: [{ type: 'text', text: 'should be blocked' }],
        fileDiff: [],
      })
    ).rejects.toThrow('remote_encrypted_write_denied');
    await expect(guarded.setPlan([])).rejects.toThrow('remote_encrypted_write_denied');
    expect(guarded.agentWrites.markTurnSeen('u1-edited')).toBe(false);
    writeAllowed = true;
    await expect(guarded.setPlan([])).resolves.toBeUndefined();
  }, 45_000);

  it('races onChanges releaseHandle against in-flight open(), awaits in-flight ensureRoom before purge, and recovers cleanly across real SIGTERM restarts', async () => {
    const host = await openRealNativeHost('races');
    const workspaceId = 'ws-native-races' as WorkspaceId;
    const seed = new Uint8Array(32).fill(0x29);
    const adapter = new RepoRoostNativeClient(host.client, workspaceId, seed);
    cleanups.push(() => adapter.closeAsync());

    for (let i = 0; i < 6; i += 1) {
      const raceStreamId = getLoroSessionHistoryStreamId(
        workspaceId,
        `session-race-${i}` as SessionId
      );
      const unsub1 = adapter.onChanges(raceStreamId, () => {});
      const unsub2 = adapter.onChanges(raceStreamId, () => {});
      const ensureRead = adapter
        .stream(raceStreamId)
        .latestTurnHeaders(1n)
        .catch(() => []);
      if (i % 2 === 0) {
        await setNativeNamespaceReceiveHalted(host.client, workspaceId, true);
        await setNativeNamespaceReceiveHalted(host.client, workspaceId, false);
      }
      unsub1();
      const purgeResult = await adapter.purgeStream(raceStreamId);
      expect(purgeResult.scrubbed).toBe(true);
      unsub2();
      await ensureRead;
    }

    const liveStreamId = getLoroSessionHistoryStreamId(workspaceId, 'session-crash' as SessionId);
    const events: Array<{ cursor: bigint | null; indexChange: boolean }> = [];
    const unsubLive = adapter.onChanges(liveStreamId, (cursor, indexChange) => {
      events.push({ cursor, indexChange });
    });
    cleanups.push(async () => unsubLive());
    const liveStream = adapter.stream(liveStreamId);
    await liveStream.create([], JSON.stringify({ msg: 'pre-crash' }));
    await waitForCondition(() => events.some((e) => e.cursor !== null && e.cursor >= 1n));

    const pid1 = await readHostPid(host.dataDir);
    const resetsBefore = events.filter((e) => e.cursor === null).length;
    process.kill(pid1, 'SIGTERM');
    await waitForCondition(async () => {
      const pidNow = await readHostPid(host.dataDir).catch(() => pid1);
      return pidNow !== pid1 && host.client.connectionState === 'connected';
    });
    await waitForCondition(() => events.filter((e) => e.cursor === null).length > resetsBefore);
    const countBefore = events.length;
    await liveStream.create([], JSON.stringify({ msg: 'post-crash' }));
    await waitForCondition(() => events.length > countBefore);

    const purged = await adapter.purgeStream(liveStreamId);
    expect(purged.scrubbed).toBe(true);
    const pid2 = await readHostPid(host.dataDir);
    process.kill(pid2, 'SIGTERM');
    await waitForCondition(async () => {
      const pidNow = await readHostPid(host.dataDir).catch(() => pid2);
      return pidNow !== pid2 && host.client.connectionState === 'connected';
    });
    expect((await host.client.engineInfo()).capabilities).toContain('roost_sync');
  }, 45_000);

  it('syncs plaintext cloud sessions over real sqlite-riverrun and enforces fetchOlderHistory & syncStream fail-closed boundaries (including offline local-owner vs partial replica)', async () => {
    const streams = await startRealStreamsServer(['lody']);
    const hostA = await openRealNativeHost('cloud-a');
    const hostB = await openRealNativeHost('cloud-b');
    const workspaceId = 'ws-cloud-roost' as WorkspaceId;

    const attachCloud = (client: NativeRoostRepoClient) =>
      attachNativeCloudWorkspace({
        client,
        workspaceId,
        streamsToken: async () => ({
          token: 'cloud-tok',
          expiresIn: 600,
          gatewayBaseUrl: streams.baseUrl,
          bucketId: 'lody',
        }),
        webSocket: false,
      });
    const cloudA = await attachCloud(hostA.client);
    const cloudB = await attachCloud(hostB.client);
    cleanups.push(async () => {
      cloudA.close();
      cloudB.close();
    });

    const adapterA = new RepoRoostNativeClient(
      hostA.client,
      workspaceId,
      new Uint8Array(32).fill(0x31)
    );
    const adapterB = new RepoRoostNativeClient(
      hostB.client,
      workspaceId,
      new Uint8Array(32).fill(0x32)
    );
    cleanups.push(() => adapterA.closeAsync());
    cleanups.push(() => adapterB.closeAsync());

    const { manager: mgrA } = await openRealManager(workspaceId);
    const sessionId = await mgrA.createSession('machine-a', 'builtin', 'claude');
    const streamId = getLoroSessionHistoryStreamId(workspaceId, sessionId);
    const docA = await mgrA.getOrCreateSessionDoc(sessionId, { skipAutoRead: true });
    const servicesA = await createNativeRoostSessionServices(docA, {
      client: hostA.client,
      workspaceId,
      adapter: adapterA,
    });
    cleanups.push(async () => servicesA.dispose?.());

    const bigBody = 'X'.repeat(520 * 1024);
    const mediumBody = 'M'.repeat(24 * 1024);
    const totalTurns = 14;
    for (let i = 0; i < totalTurns; i += 1) {
      await servicesA.sessionData.commands.appendTurn({
        id: `u-${i}`,
        role: 'user',
        timestamp: new Date(1700000000000 + i * 1000).toISOString(),
        status: 'handled',
        items: [{ type: 'text', text: i === 2 ? `BIG:${bigBody}` : `turn-${i}:${mediumBody}` }],
        fileDiff: [],
      });
    }
    expect(await servicesA.waitUntilSynced!({ timeoutMs: 15_000 })).toBe(true);

    const nonPrefixImport = await servicesA.sessionData.commands.applyHistoryImport({
      mode: 'resolve-conflict',
      externalHistory: {
        provider: 'codex',
        externalSessionId: 'ext-1',
        status: 'sync_conflict',
        importedTurnCount: 1,
        replayDigest: 'digest-old',
        hashVersion: 2,
        importedTurnHashes: ['h-old-0'],
        lastSyncedAt: '2026-12-07T00:04:00.000Z',
      },
      replay: {
        hashVersion: 2,
        replayDigest: 'digest-non-prefix-cloud',
        turnHashes: ['h-different'],
        history: [
          {
            id: 'u-rewritten',
            role: 'user',
            timestamp: '2026-12-07T00:05:00.000Z',
            status: 'handled',
            items: [{ type: 'text', text: 'non-prefix rewrite blocked on cloud' }],
            fileDiff: [],
          },
        ],
        droppedNotifications: 0,
      },
    });
    expect(nonPrefixImport.status).toBe('rejected');
    expect(
      nonPrefixImport.status === 'rejected' &&
        'issues' in nonPrefixImport.reason &&
        nonPrefixImport.reason.issues.some(
          (issue) => issue.code === 'synced_generation_rotation_unsupported'
        )
    ).toBe(true);

    expect(await adapterB.syncStream(streamId, { pullOnly: true, timeoutMs: 15_000 })).toBe(true);
    const tailHeaders = await adapterB.stream(streamId).latestTurnHeaders(50n);
    expect(tailHeaders.length).toBeLessThan(totalTurns);

    const fetchLocalB = createNativeRoostFetchOlderHistory({
      client: hostB.client,
      workspaceId,
      adapter: adapterB,
      remotePeerWrite: false,
    });
    const fetchRemoteB = createNativeRoostFetchOlderHistory({
      client: hostB.client,
      workspaceId,
      adapter: adapterB,
      remotePeerWrite: true,
    });
    setNativeNamespaceRemote(hostB.client, workspaceId, undefined);
    setNativeNamespaceCloudSynced(hostB.client, workspaceId, true);
    await expect(fetchLocalB(streamId)).rejects.toThrow(RoostCloudHistoryTransportError);
    await expect(fetchRemoteB(streamId)).rejects.toThrow(RoostCloudHistoryTransportError);

    setNativeNamespaceRemote(hostB.client, workspaceId, NATIVE_CLOUD_REMOTE_ID);
    let reachedStart = false;
    for (let page = 0; page < 16 && !reachedStart; page += 1) {
      const win = await fetchRemoteB(streamId);
      reachedStart = win.reachedStart;
    }
    expect(reachedStart).toBe(true);
    const fullHeadersB = await adapterB.stream(streamId).latestTurnHeaders(50n);
    expect(fullHeadersB.length).toBeGreaterThanOrEqual(totalTurns);

    const fetchLocalA = createNativeRoostFetchOlderHistory({
      client: hostA.client,
      workspaceId,
      adapter: adapterA,
      remotePeerWrite: false,
    });
    const fetchRemoteA = createNativeRoostFetchOlderHistory({
      client: hostA.client,
      workspaceId,
      adapter: adapterA,
      remotePeerWrite: true,
    });
    setNativeNamespaceRemote(hostA.client, workspaceId, undefined);
    setNativeNamespaceCloudSynced(hostA.client, workspaceId, true);
    expect(await adapterA.syncStream(streamId, { timeoutMs: 2_000 })).toBe(false);
    expect(await fetchLocalA(streamId)).toEqual({
      reachedStart: false,
      hasPendingDependencies: false,
      batches: 0,
      localOnly: true,
    });
    await expect(fetchRemoteA(streamId)).rejects.toThrow(RoostCloudHistoryTransportError);
    expect((await servicesA.sessionData.history.readAll()).length).toBe(totalTurns);

    expect(await fetchLocalA('local-unrouted-stream')).toEqual({
      reachedStart: true,
      hasPendingDependencies: false,
      batches: 0,
    });

    await setNativeNamespaceReceiveHalted(hostA.client, workspaceId, true);
    await expect(fetchLocalA(streamId)).rejects.toSatisfy(
      (err: unknown) => err instanceof StoreError && err.code === 'closed'
    );
    await setNativeNamespaceReceiveHalted(hostA.client, workspaceId, false);

    setNativeNamespaceRemote(hostA.client, workspaceId, NATIVE_CLOUD_REMOTE_ID);
    await hostA.client.configureRemote(workspaceId, {
      remote_id: NATIVE_CLOUD_REMOTE_ID,
      base_url: streams.baseUrl,
      bucket: 'lody',
      encrypted: false,
      paused: true,
      routes: withNativeRoostRoute(workspaceId, [], true),
    });
    expect(await adapterA.syncStream(streamId, { timeoutMs: 5_000 })).toBe(false);

    const deadServer = createServer();
    await new Promise<void>((resolve) => deadServer.listen(0, '127.0.0.1', resolve));
    const deadPort = (deadServer.address() as AddressInfo).port;
    await new Promise<void>((resolve) => deadServer.close(() => resolve()));

    await hostA.client.configureRemote(workspaceId, {
      remote_id: NATIVE_CLOUD_REMOTE_ID,
      base_url: `http://127.0.0.1:${deadPort}`,
      bucket: 'lody',
      encrypted: false,
      paused: false,
      routes: withNativeRoostRoute(workspaceId, [], true),
    });
    expect(await fetchLocalA(streamId)).toEqual({
      reachedStart: false,
      hasPendingDependencies: false,
      batches: 0,
      localOnly: true,
    });
    await expect(fetchRemoteA(streamId)).rejects.toThrow();
  }, 45_000);

  it('enforces E2EE halt/resume, finishNativeWipe non-resurrection with zero plaintext in riverrun, and cross-interops native content-v1 <-> @lody/e2ee-core over lody-ec only', async () => {
    const streams = await startRealStreamsServer(['lody', 'lody-ec']);
    const proxy = await startRecordingProxy(streams.baseUrl);
    const hostNative = await openRealNativeHost('e2ee-native');
    const workDir = await mkdtemp(join(tmpdir(), 'lody-roost-e2ee-interop-'));
    cleanups.push(() => rm(workDir, { recursive: true, force: true }));

    const workspaceId = 'ws-e2ee-interop' as WorkspaceId;
    const epochKeyBytes = new Uint8Array(32).fill(0x5a);
    const { owner, peer, genesis, ledger } = await Effect.runPromise(
      makeRoostTestLedger(21, epochKeyBytes, 22)
    );
    const ownerP384 = wasmP384Key(fillSeed(21), 'device')!;
    const genesisBytes = genesis.toBytes();
    const genesisHex = Buffer.from(genesisBytes).toString('hex');
    const nativeWriter = `machine:${Buffer.from(owner.raw).toString('hex')}`;

    const admittedDevices = [
      { deviceId: owner.deviceId.toBytes(), publicKey: owner.bundle.signingPublicKey },
      { deviceId: peer!.deviceId.toBytes(), publicKey: peer!.bundle.signingPublicKey },
    ];

    const e2eeHandle = await attachNativeEncryptedWorkspace({
      client: hostNative.client,
      workspaceId,
      genesisHash: genesisHex,
      writer: nativeWriter,
      contentToken: async () => ({
        token: 'e2ee-tok',
        bucketId: 'lody-ec',
        gatewayBaseUrl: proxy.baseUrl,
        expiresIn: 600,
      }),
      syncKeyring: async () => {
        await hostNative.client.keyringConfigure(workspaceId, genesisBytes, {
          contentVersion: 1,
        });
        await hostNative.client.keyringAdmitDevices(workspaceId, admittedDevices);
        await hostNative.client.keyringInstallEpoch(workspaceId, 0, epochKeyBytes);
        await hostNative.client.keyringSetDeviceSigner(
          workspaceId,
          nativeWriter,
          owner.deviceId.toBytes(),
          ownerP384.pkcs8
        );
        await hostNative.client.keyringSetSealEpoch(workspaceId, 0);
        return { mayWrite: true };
      },
      pendingWipe: nativePendingWipeMarker(hostNative.dataDir, workspaceId),
      identities: nativeLocalIdentities(hostNative.dataDir, workspaceId),
      webSocket: false,
    });
    cleanups.push(async () => e2eeHandle.close());

    await waitForCondition(
      () => nativeNamespaceRemote(hostNative.client, workspaceId) !== undefined
    );

    const nativeRoostSeed = new Uint8Array(32).fill(0x61);
    const nativeAdapter = new RepoRoostNativeClient(
      hostNative.client,
      workspaceId,
      nativeRoostSeed
    );
    cleanups.push(() => nativeAdapter.closeAsync());

    const nativeFactory = createNativeRoostSessionBackendFactory(() => ({
      client: hostNative.client,
      workspaceId,
      adapter: nativeAdapter,
    }));
    const { manager } = await openRealManager(workspaceId, {
      sessionHistoryFactory: nativeFactory,
    });
    const sessionId = await manager.createSession(
      'machine-owner' as MachineId,
      'builtin',
      'claude'
    );
    const streamId = getLoroSessionHistoryStreamId(workspaceId, sessionId);
    const nativeDoc = await manager.getOrCreateSessionDoc(sessionId, { skipAutoRead: true });
    const nativeBackend = await nativeFactory(nativeDoc, { historyBackend: 'roost' });
    cleanups.push(async () => nativeBackend.dispose?.());
    await nativeBackend.initialize({ skipAutoRead: true });

    const secretFromNative = 'TOP_SECRET_NATIVE_E2EE_PAYLOAD_987654';
    await nativeBackend.appendUserTurn({
      id: 'u-native-secret',
      role: 'user',
      timestamp: '2026-12-07T01:00:00.000Z',
      status: 'pending',
      items: [{ type: 'text', text: secretFromNative }],
      fileDiff: [],
    });
    expect(await nativeAdapter.syncStream(streamId, { timeoutMs: 15_000 })).toBe(true);

    const scope = Effect.runSync(Scope.make());
    cleanups.push(() => Effect.runPromise(Scope.close(scope, undefined as never)));
    const makeJsProvider = (signer: DeviceKeySigner): PayloadProtectionProvider => {
      const descriptor = encryptedRoostHistoryRoom(workspaceId, sessionId);
      const binding = Effect.runSync(
        makeStreamsUpdateBinding({
          genesis,
          resource: descriptor.resource,
          model: descriptor.model,
          writeEpoch: 0,
          signer,
          ledger,
          readEpochKey: (epoch) =>
            epoch === 0
              ? Effect.succeed(Result.getOrThrow(Bytes.epochKey(epochKeyBytes.slice())))
              : Effect.fail(new Error('missing-key')),
        }).pipe(Scope.provide(scope))
      );
      return {
        maxSealOverheadBytes: 4096,
        seal: (request) => Effect.runPromise(binding.seal(request)),
        open: (request) => Effect.runPromise(binding.open(request)),
      };
    };
    const peerProvider = makeJsProvider(peer!.ledgerSigner);
    const remoteReadDb = join(workDir, 'peer-remote-read.sqlite3');
    const peerRemoteRead = new RoostRemoteReadSyncLegacy({
      workspaceId,
      streamsBaseUrl: proxy.baseUrl,
      bucketId: 'lody-ec',
      payloadProtection: { resolveProvider: () => peerProvider },
      dbPath: remoteReadDb,
      webSocketEnabled: false,
      auth: () => Effect.succeed('e2ee-tok'),
      logger: getDefaultLogger(),
    });
    cleanups.push(() => peerRemoteRead.close());

    expect(await peerRemoteRead.syncSession(sessionId, { timeoutMs: 15_000 })).toBe(true);
    const peerReaderClient = new RoostNativeClient({
      dbPath: remoteReadDb,
      seed: new Uint8Array(32).fill(0x62),
      allowedOwners: 'any',
      maxQueuedRequests: 32,
      maxQueuedBytes: 40 * 1024 * 1024,
    });
    await peerReaderClient.ready;
    try {
      const peerHeaders = await peerReaderClient
        .stream(roostRemoteLocalStreamId(workspaceId, sessionId))
        .latestTurnHeaders(10n);
      expect(peerHeaders.length).toBeGreaterThanOrEqual(1);
      const turns = await peerReaderClient
        .stream(roostRemoteLocalStreamId(workspaceId, sessionId))
        .readTurns(peerHeaders.map((h) => h.turnId));
      const allJson = turns.map((t) => (t.kind === 'found' ? t.turn.contentJson : '')).join('\n');
      expect(allJson).toContain(secretFromNative);
    } finally {
      await peerReaderClient.close();
    }

    const secretFromJsPeer = 'TOP_SECRET_JS_PEER_E2EE_PAYLOAD_123456';
    const peerWriteDb = join(workDir, 'peer-write.sqlite3');
    const peerWriteSeed = new Uint8Array(32).fill(0x63);
    const peerWriteClient = new RoostNativeClient({
      dbPath: peerWriteDb,
      seed: peerWriteSeed,
      allowedOwners: 'any',
      maxQueuedRequests: 32,
      maxQueuedBytes: 40 * 1024 * 1024,
    });
    await peerWriteClient.ready;
    const peerSync = new RoostStreamsSyncLegacy({
      workspaceId,
      streamsBaseUrl: proxy.baseUrl,
      bucketId: 'lody-ec',
      payloadProtection: { resolveProvider: () => peerProvider },
      acquireOwner: async () => ({
        client: peerWriteClient,
        owner: Identity.fromSeed(peerWriteSeed).owner(),
        release: async () => undefined,
      }),
      webSocketEnabled: false,
      auth: () => Effect.succeed('e2ee-tok'),
      isOwned: async () => true,
      isSessionActive: () => true,
      logger: getDefaultLogger(),
    });
    cleanups.push(async () => {
      await peerSync.close();
      await peerWriteClient.close();
    });

    const peerWriteStream = peerWriteClient.stream(streamId);
    const peerCreated = await peerWriteStream.create(
      [],
      canonicalJson({
        type: 'lody.message',
        businessId: 'u-js-peer-secret',
        segmentId: 'primary',
        body: {
          id: 'u-js-peer-secret',
          role: 'user',
          timestamp: '2026-12-07T01:05:00.000Z',
          status: 'pending',
          items: [{ type: 'text', text: secretFromJsPeer }],
          fileDiff: [],
        },
      })
    );
    const peerTurnId = peerCreated.updates[0]!.turnId;
    await peerWriteStream.seal(peerTurnId, 1n);
    expect(await peerSync.syncSession(sessionId, { timeoutMs: 15_000 })).toBe(true);

    expect(await nativeAdapter.syncStream(streamId, { pullOnly: true, timeoutMs: 15_000 })).toBe(
      true
    );
    const nativePeerTurn = await nativeAdapter.stream(streamId).readTurn(peerTurnId);
    expect(nativePeerTurn.kind).toBe('found');
    if (nativePeerTurn.kind === 'found') {
      expect(nativePeerTurn.turn.contentJson).toContain(secretFromJsPeer);
    }

    expect(proxy.paths.some((p) => p.includes('/ds/lody-ec/'))).toBe(true);
    expect(proxy.paths.some((p) => /\/ds\/lody(\/|\?|$)/.test(p))).toBe(false);
    const riverrunBytes = await readFile(streams.dbPath);
    expect(riverrunBytes.includes(Buffer.from(secretFromNative))).toBe(false);
    expect(riverrunBytes.includes(Buffer.from(secretFromJsPeer))).toBe(false);

    const unsubHalt = nativeAdapter.onChanges(streamId, () => {});
    cleanups.push(async () => unsubHalt());

    await e2eeHandle.setHalted(true);
    expect(await nativeAdapter.syncStream(streamId, { timeoutMs: 2_000 })).toBe(false);
    await expect(nativeAdapter.stream(streamId).latestTurnHeaders(5n)).rejects.toSatisfy(
      (err: unknown) => err instanceof StoreError && err.code === 'closed'
    );

    await e2eeHandle.setHalted(false);
    await waitForCondition(
      () => nativeNamespaceRemote(hostNative.client, workspaceId) !== undefined
    );
    expect(
      (await nativeAdapter.stream(streamId).latestTurnHeaders(10n)).length
    ).toBeGreaterThanOrEqual(2);

    const nsFile = namespaceFilePath(hostNative.dataDir, workspaceId);
    expect(existsSync(nsFile)).toBe(true);
    await finishNativeWipe({
      client: hostNative.client,
      workspaceId,
      pendingWipe: nativePendingWipeMarker(hostNative.dataDir, workspaceId),
      identities: nativeLocalIdentities(hostNative.dataDir, workspaceId),
    });
    await expect(
      nativeAdapter.stream(streamId).create([], JSON.stringify({ afterWipe: true }))
    ).rejects.toSatisfy((err: unknown) => err instanceof StoreError && err.code === 'closed');
    expect(await nativeAdapter.syncStream(streamId, { timeoutMs: 2_000 })).toBe(false);
    expect(existsSync(nsFile)).toBe(false);
  }, 60_000);

  it('keeps local-owned E2EE fetchOlderHistory working during token-provider outages while failing closed on partial/remote reads, and isolates unrelated protection-blocked rooms in syncStream', async () => {
    const streams = await startRealStreamsServer(['lody-ec']);
    const hostA = await openRealNativeHost('e2ee-containment-a');
    const hostB = await openRealNativeHost('e2ee-containment-b');
    const workDir = await mkdtemp(join(tmpdir(), 'lody-roost-e2ee-containment-'));
    cleanups.push(() => rm(workDir, { recursive: true, force: true }));

    const workspaceId = 'ws-e2ee-containment' as WorkspaceId;
    const epoch0Key = new Uint8Array(32).fill(0x5b);
    const epoch1Key = new Uint8Array(32).fill(0x5c);
    const { owner, peer, genesis } = await Effect.runPromise(
      makeRoostTestLedger(31, epoch0Key, 32)
    );
    const ownerP384 = wasmP384Key(fillSeed(31), 'device')!;
    const peerP384 = wasmP384Key(fillSeed(32), 'device')!;
    const genesisBytes = genesis.toBytes();
    const genesisHex = Buffer.from(genesisBytes).toString('hex');
    const writerA = `machine:${Buffer.from(owner.raw).toString('hex')}`;
    const writerB = `machine:${Buffer.from(peer!.raw).toString('hex')}`;
    const admittedDevices = [
      { deviceId: owner.deviceId.toBytes(), publicKey: owner.bundle.signingPublicKey },
      { deviceId: peer!.deviceId.toBytes(), publicKey: peer!.bundle.signingPublicKey },
    ];

    let tokenProviderOnlineA = true;
    let tokenProviderOnlineB = true;
    const attach = (
      host: Awaited<ReturnType<typeof openRealNativeHost>>,
      writer: string,
      deviceId: Uint8Array,
      pkcs8: Uint8Array,
      isOnline: () => boolean
    ) =>
      attachNativeEncryptedWorkspace({
        client: host.client,
        workspaceId,
        genesisHash: genesisHex,
        writer,
        contentToken: async () => {
          if (!isOnline()) {
            throw Object.assign(new TypeError('fetch failed'), {
              cause: Object.assign(new Error('connect ECONNREFUSED 127.0.0.1:443'), {
                code: 'ECONNREFUSED',
              }),
            });
          }
          return {
            token: 'e2ee-tok',
            bucketId: 'lody-ec',
            gatewayBaseUrl: streams.baseUrl,
            expiresIn: 600,
          };
        },
        syncKeyring: async () => {
          await host.client.keyringConfigure(workspaceId, genesisBytes, { contentVersion: 1 });
          await host.client.keyringAdmitDevices(workspaceId, admittedDevices);
          await host.client.keyringInstallEpoch(workspaceId, 0, epoch0Key);
          await host.client.keyringSetDeviceSigner(workspaceId, writer, deviceId, pkcs8);
          await host.client.keyringSetSealEpoch(workspaceId, 0);
          return { mayWrite: true };
        },
        pendingWipe: nativePendingWipeMarker(host.dataDir, workspaceId),
        identities: nativeLocalIdentities(host.dataDir, workspaceId),
        webSocket: false,
      });

    const handleA = await attach(
      hostA,
      writerA,
      owner.deviceId.toBytes(),
      ownerP384.pkcs8,
      () => tokenProviderOnlineA
    );
    const handleB = await attach(
      hostB,
      writerB,
      peer!.deviceId.toBytes(),
      peerP384.pkcs8,
      () => tokenProviderOnlineB
    );
    cleanups.push(async () => {
      handleA.close();
      handleB.close();
    });
    await waitForCondition(() => nativeNamespaceRemote(hostA.client, workspaceId) !== undefined);
    await waitForCondition(() => nativeNamespaceRemote(hostB.client, workspaceId) !== undefined);

    const adapterA = new RepoRoostNativeClient(hostA.client, workspaceId, fillSeed(41));
    const adapterB = new RepoRoostNativeClient(hostB.client, workspaceId, fillSeed(42));
    cleanups.push(() => adapterA.closeAsync());
    cleanups.push(() => adapterB.closeAsync());

    const blockedSessionId = 'sess-epoch1-blocked' as SessionId;
    const blockedStreamId = getLoroSessionHistoryStreamId(workspaceId, blockedSessionId);
    await hostB.client.keyringInstallEpoch(workspaceId, 1, epoch1Key);
    await hostB.client.keyringSetSealEpoch(workspaceId, 1);
    const blockedPeerCreate = await adapterB
      .stream(blockedStreamId)
      .create([], JSON.stringify({ secretEpoch1: true }));
    await adapterB.stream(blockedStreamId).seal(blockedPeerCreate.updates[0]!.turnId, 1n);
    expect(await adapterB.syncStream(blockedStreamId, { timeoutMs: 15_000 })).toBe(true);
    await hostB.client.keyringSetSealEpoch(workspaceId, 0);

    const sealBlockedRoom = {
      kind: 'roost_stream' as const,
      id: getLoroSessionHistoryStreamId(workspaceId, 'sess-seal-blocked' as SessionId),
    };
    await hostA.client.createRoom(workspaceId, sealBlockedRoom, 'encrypted');
    await hostA.client.keyringSetDeviceSigner(
      workspaceId,
      'other-temp-writer',
      peer!.deviceId.toBytes(),
      peerP384.pkcs8
    );
    await hostA.client.keyringHoldSealing(workspaceId, 'other-temp-writer');
    await hostA.client.roostWriteBatch(
      workspaceId,
      sealBlockedRoom,
      fillSeed(44),
      [{ kind: 'create', contentJson: JSON.stringify({ unrelatedSealBlock: true }) }],
      { writer: 'other-temp-writer' }
    );

    expect(await adapterA.syncStream(blockedStreamId, { pullOnly: true, timeoutMs: 10_000 })).toBe(
      false
    );
    expect(await adapterA.syncStream(blockedStreamId, { timeoutMs: 10_000 })).toBe(false);
    const statuses = await hostA.client.getRemoteStatus(workspaceId, NATIVE_CONTENT_REMOTE_ID);
    expect(statuses.some((s) => s.health === 'protection_blocked')).toBe(true);

    const healthySessionId = 'sess-healthy-sibling' as SessionId;
    const healthyStreamId = getLoroSessionHistoryStreamId(workspaceId, healthySessionId);
    const totalHealthyTurns = 6;
    let prev: { id: Uint8Array; hash: Uint8Array } | undefined;
    for (let i = 0; i < totalHealthyTurns; i += 1) {
      const body = i >= 1 && i <= 3 ? randomBytes(120 * 1024).toString('hex') : `small-${i}`;
      const created = await adapterA
        .stream(healthyStreamId)
        .create(prev ? [prev] : [], JSON.stringify({ idx: i, body }));
      const turnId = created.updates[0]!.turnId;
      await adapterA.stream(healthyStreamId).seal(turnId, 1n);
      const header = await adapterA.stream(healthyStreamId).readTurnHeader(turnId);
      expect(header.kind).toBe('found');
      if (header.kind === 'found' && header.turn.sealed) {
        prev = { id: turnId, hash: header.turn.sealed };
      }
      expect(await adapterA.syncStream(healthyStreamId, { timeoutMs: 15_000 })).toBe(true);
    }
    expect(await adapterA.syncStream(healthyStreamId, { pullOnly: true, timeoutMs: 15_000 })).toBe(
      true
    );
    expect(await adapterA.syncStream(sealBlockedRoom.id, { timeoutMs: 10_000 })).toBe(false);

    expect(await adapterB.syncStream(healthyStreamId, { pullOnly: true, timeoutMs: 15_000 })).toBe(
      true
    );
    const tailHeadersB = await adapterB.stream(healthyStreamId).latestTurnHeaders(10n);
    expect(tailHeadersB.length).toBeLessThan(totalHealthyTurns);

    tokenProviderOnlineA = false;
    tokenProviderOnlineB = false;
    const pidA = await readHostPid(hostA.dataDir);
    const pidB = await readHostPid(hostB.dataDir);
    process.kill(pidA, 'SIGTERM');
    process.kill(pidB, 'SIGTERM');
    await waitForCondition(async () => {
      const nowA = await readHostPid(hostA.dataDir).catch(() => pidA);
      const nowB = await readHostPid(hostB.dataDir).catch(() => pidB);
      return (
        nowA !== pidA &&
        nowB !== pidB &&
        hostA.client.connectionState === 'connected' &&
        hostB.client.connectionState === 'connected'
      );
    }, 30_000);

    const outageStreamId = getLoroSessionHistoryStreamId(
      workspaceId,
      'sess-created-during-outage' as SessionId
    );
    await adapterA.stream(outageStreamId).create([], JSON.stringify({ createdOffline: true }));

    const fetchLocalA = createNativeRoostFetchOlderHistory({
      client: hostA.client,
      workspaceId,
      adapter: adapterA,
      remotePeerWrite: false,
    });
    const fetchRemoteA = createNativeRoostFetchOlderHistory({
      client: hostA.client,
      workspaceId,
      adapter: adapterA,
      remotePeerWrite: true,
    });
    const fetchLocalB = createNativeRoostFetchOlderHistory({
      client: hostB.client,
      workspaceId,
      adapter: adapterB,
      remotePeerWrite: false,
    });
    expect(await fetchLocalA(outageStreamId)).toEqual({
      reachedStart: false,
      hasPendingDependencies: false,
      batches: 0,
      localOnly: true,
    });
    await expect(fetchRemoteA(outageStreamId)).rejects.toThrow(/fetch failed/);
    await expect(fetchLocalB(healthyStreamId)).rejects.toThrow(RoostCloudHistoryTransportError);
  }, 60_000);
});

async function startStreamsTokenServer(gatewayBaseUrl: string) {
  const server = createServer((req, res) => {
    if (req.method === 'POST' && req.url === '/api/loro-streams/token') {
      res.writeHead(200, { 'Content-Type': 'application/json' });
      res.end(JSON.stringify({ token: 'cloud-tok', expiresIn: 600, gatewayBaseUrl }));
      return;
    }
    res.writeHead(404);
    res.end();
  });
  await new Promise<void>((resolve) => server.listen(0, '127.0.0.1', resolve));
  cleanups.push(
    () =>
      new Promise<void>((resolve) => {
        server.close(() => resolve());
        server.closeAllConnections();
      })
  );
  return { baseUrl: `http://127.0.0.1:${(server.address() as AddressInfo).port}` };
}

async function setupNativeCliEnvironment(platform: 'local' | 'cloud', enableE2ee = false) {
  const prevEnv = { ...process.env };
  const tempDir = await mkdtemp(join(tmpdir(), `lody-roost-native-cli-${platform}-`));
  const logger = silentLogger();
  ensureTestPresence(logger);
  process.env.LODY_PLATFORM = platform;
  process.env.LODY_DATA_DIR = join(tempDir, '.lody-oss');
  process.env.LODY_NATIVE_WORKSPACE_META = '1';
  process.env.LODY_LORO_STREAMS_WS_ENABLED = '0';
  process.env.LODY_HTTP_TRANSPORT = 'default';
  if (enableE2ee) process.env.LODY_NATIVE_E2EE = '1';
  else delete process.env.LODY_NATIVE_E2EE;
  if (platform === 'local') applyLocalPlatformEnv();

  const dataDir = nativeRepoDataDir(platform);
  const connection = await connectNativeRepo({ dataDir, launcher });
  expect(await nativeSupportsRoost(connection.client)).toBe(true);

  cleanups.push(async () => {
    await existingNativeRepoConnection(dataDir)
      ?.then((conn) => conn.close())
      .catch(() => undefined);
    const pid = await readHostPid(dataDir).catch(() => undefined);
    if (pid) {
      try {
        process.kill(pid, 'SIGTERM');
      } catch {}
    }
    process.env = prevEnv;
    await rm(tempDir, { recursive: true, force: true }).catch(() => undefined);
  });

  return {
    tempDir,
    dataDir,
    logger,
    client: connection.client as NativeRoostRepoClient,
  };
}

async function roostRoomExists(
  client: NativeRoostRepoClient,
  workspaceId: WorkspaceId,
  streamId: string
): Promise<boolean> {
  try {
    await client.roostRead(
      workspaceId,
      { kind: 'roost_stream', id: streamId },
      { kind: 'headers', after: '00000000000000000000000000000000', limit: 1 }
    );
    return true;
  } catch (error) {
    if (error instanceof RepoRpcError && error.code === 'room_not_found') return false;
    throw error;
  }
}

describe('Slice 3 zero-mock integration (real LoroDocumentManager + real SessionDocument + real externalDocs + real sqlite-riverrun + real E2EE)', () => {
  it('wires real LoroDocumentManager externalDocs waitUntilSynced, doc-existence-changed purge/resurrection, and daemon remote plaintext delegation without spurious local roost_stream rooms', async () => {
    const streams = await startRealStreamsServer(['lody']);
    const tokenServer = await startStreamsTokenServer(streams.baseUrl);
    const env = await setupNativeCliEnvironment('cloud', false);
    const hostPeer = await openRealNativeHost('slice3-peer');

    const workspaceId = 'ws-slice3-docmgr' as WorkspaceId;
    const localMachineId = 'machine-slice3-local' as MachineId;
    const remoteMachineId = 'machine-slice3-remote' as MachineId;

    const peerCloud = await attachNativeCloudWorkspace({
      client: hostPeer.client,
      workspaceId,
      streamsToken: async () => ({
        token: 'cloud-tok',
        expiresIn: 600,
        gatewayBaseUrl: streams.baseUrl,
        bucketId: 'lody',
      }),
      webSocket: false,
    });
    cleanups.push(async () => peerCloud.close());
    const peerAdapter = new RepoRoostNativeClient(hostPeer.client, workspaceId, fillSeed(0x81));
    cleanups.push(() => peerAdapter.closeAsync());

    const remoteSessionId = 'session-remote-plain-1' as SessionId;
    const remoteStreamId = getLoroSessionHistoryStreamId(workspaceId, remoteSessionId);
    {
      const { manager: peerMgr } = await openRealManager(workspaceId);
      const remoteSeedDoc = await peerMgr.getOrCreateSessionDoc(remoteSessionId, {
        skipAutoRead: true,
      });
      const peerServices = await createNativeRoostSessionServices(remoteSeedDoc, {
        client: hostPeer.client,
        workspaceId,
        adapter: peerAdapter,
      });
      await peerServices.sessionData.commands.appendTurn({
        id: 'u-remote-plain-1',
        role: 'user',
        timestamp: '2026-12-08T00:01:00.000Z',
        status: 'handled',
        items: [{ type: 'text', text: 'remote plaintext turn read via ownerHistoryRouter' }],
        fileDiff: [],
      });
      expect(await peerServices.waitUntilSynced!({ timeoutMs: 15_000 })).toBe(true);
      await peerServices.dispose?.();
      await peerMgr.cleanUp({ fast: false, preserveSessionStatus: true });
    }

    const orphanSessionId = 'session-orphan-missing' as SessionId;
    const orphanStreamId = getLoroSessionHistoryStreamId(workspaceId, orphanSessionId);
    await env.client.createRoom(
      workspaceId,
      { kind: 'roost_stream', id: orphanStreamId },
      'plaintext'
    );

    const streamsTokens = createCloudStreamsTokenPort({
      token: 'cli-tok',
      authBaseUrl: tokenServer.baseUrl,
      authSiteUrl: tokenServer.baseUrl,
      logger: env.logger,
    });
    cleanups.push(() => streamsTokens.closeLegacy());

    const auth: AuthContext = {
      token: 'cli-tok',
      userId: 'user-slice3',
      userName: 'Slice 3 User',
      userEmail: 'slice3@example.com',
      machineId: localMachineId,
      machineName: 'local-host',
    };

    let manager!: LoroDocumentManager;
    let ownerHistoryRouterCalls = 0;
    const commandHistoryFactory = createCommandSessionHistoryFactory(
      () => manager,
      auth,
      workspaceId
    );
    const daemonRemoteFactory = routeRemoteOwnedSessionHistory(
      localMachineId,
      createDaemonRemoteRoostSessionHistoryFactory(
        {
          getSync: () => manager.getRoostRemoteReadSync(),
          subscribe: (sid, listener) => manager.subscribeRoostRemoteRead(sid, listener),
        },
        commandHistoryFactory
      )
    );
    const ownerHistoryRouter: SessionBackendFactory = (doc, meta) => {
      ownerHistoryRouterCalls += 1;
      return daemonRemoteFactory(doc, meta);
    };

    manager = await LoroDocumentManager.create(workspaceId, auth.userId, env.logger, {
      attachRemoteOnCreate: true,
      attachCloudEphemeralSinks: false,
      streamsTokens,
      cloudBilling: null,
      localMachineId,
      ownerHistoryRouter,
    });
    cleanups.push(() => manager.cleanUp({ fast: false, preserveSessionStatus: true }));
    manager.enableRoostCloudHistory(localMachineId);

    expect(manager.repo.metadataMode).toBe('external');
    expect(manager.hasNativeRoostHistory()).toBe(true);
    expect(manager.getRoostRemoteReadSync()).toBeDefined();

    const localSessionId = await manager.createSession(localMachineId, 'builtin', 'claude');
    await manager.repo.upsertDocMeta(getSessionRoomId(localSessionId), { historyBackend: 'roost' });
    const localDoc = await manager.getOrCreateSessionDoc(localSessionId, { skipAutoRead: true });
    const localBackend = await createSessionBackend(localDoc);
    expect(localBackend.kind).toBe('roost');
    expect(ownerHistoryRouterCalls).toBe(0);

    await localBackend.appendUserTurn({
      id: 'u-local-sync-1',
      role: 'user',
      timestamp: '2026-12-08T00:00:00.000Z',
      status: 'pending',
      items: [
        { type: 'text', text: 'confirmed on real riverrun via SessionDocument.waitUntilSynced' },
      ],
      fileDiff: [],
    });
    expect(await localDoc.waitUntilSynced({ timeoutMs: 15_000 })).toBe(true);
    expect(await localBackend.waitUntilSynced({ timeoutMs: 15_000 })).toBe(true);

    const localStreamId = getLoroSessionHistoryStreamId(workspaceId, localSessionId);
    expect(await peerAdapter.syncStream(localStreamId, { pullOnly: true, timeoutMs: 15_000 })).toBe(
      true
    );
    const peerPulledHeaders = await peerAdapter.stream(localStreamId).latestTurnHeaders(10n);
    expect(peerPulledHeaders.length).toBeGreaterThanOrEqual(1);
    const peerPulledTurns = await peerAdapter
      .stream(localStreamId)
      .readTurns(peerPulledHeaders.map((h) => h.turnId));
    expect(
      peerPulledTurns.some(
        (t) =>
          t.kind === 'found' &&
          t.turn.contentJson.includes(
            'confirmed on real riverrun via SessionDocument.waitUntilSynced'
          )
      )
    ).toBe(true);

    await manager.repo.upsertDocMeta(getSessionRoomId(remoteSessionId), {
      id: remoteSessionId,
      machineId: remoteMachineId,
      createdAt: '2026-12-08T00:01:00.000Z',
      userId: auth.userId,
      isArchived: false,
      cliType: 'builtin',
      agentType: 'claude',
      historyBackend: 'roost',
    });

    const remoteDoc = await manager.getOrCreateSessionDoc(remoteSessionId, { skipAutoRead: true });
    expect(ownerHistoryRouterCalls).toBeGreaterThanOrEqual(1);
    const remoteBackend = await createSessionBackend(remoteDoc);
    const remoteHistory = await remoteBackend.readHistory();
    expect(remoteHistory.map((t) => t.id)).toEqual(['u-remote-plain-1']);

    await manager.syncDocOrThrow(getSessionRoomId(remoteSessionId), {
      timeoutMs: 10_000,
      reason: 'remote-plaintext-check',
    });
    await manager.cleanSessionDoc(remoteSessionId);
    const remoteSnapshot = await manager.getSessionHistorySnapshot(remoteSessionId);
    expect(remoteSnapshot.map((t) => t.id)).toEqual(['u-remote-plain-1']);

    expect(await roostRoomExists(env.client, workspaceId, remoteStreamId)).toBe(false);
    expect(await roostRoomExists(env.client, workspaceId, orphanStreamId)).toBe(true);
    expect(await roostRoomExists(env.client, workspaceId, localStreamId)).toBe(true);

    await manager.repo.deleteDoc(getSessionRoomId(localSessionId));
    await manager.repo.flush();
    expect((await manager.repo.getDocMeta(getSessionRoomId(localSessionId)))?.deleted).toBe(true);
    expect(await roostRoomExists(env.client, workspaceId, localStreamId)).toBe(true);
    expect((await localBackend.readHistory()).map((t) => t.id)).toEqual(['u-local-sync-1']);
    await manager.cleanSessionDoc(localSessionId);
    await waitForCondition(
      async () => !(await roostRoomExists(env.client, workspaceId, localStreamId))
    );

    const resurrectSessionId = await manager.createSession(localMachineId, 'builtin', 'claude');
    await manager.repo.upsertDocMeta(getSessionRoomId(resurrectSessionId), {
      historyBackend: 'roost',
    });
    const resurrectDoc = await manager.getOrCreateSessionDoc(resurrectSessionId, {
      skipAutoRead: true,
    });
    const resurrectBackend = await createSessionBackend(resurrectDoc);
    await resurrectBackend.appendUserTurn({
      id: 'u-resurrect-1',
      role: 'user',
      timestamp: '2026-12-08T00:02:00.000Z',
      status: 'handled',
      items: [{ type: 'text', text: 'must survive deleted->active race' }],
      fileDiff: [],
    });
    const resurrectStreamId = getLoroSessionHistoryStreamId(workspaceId, resurrectSessionId);
    const resurrectDocId = getSessionRoomId(resurrectSessionId);

    await manager.repo.deleteDoc(resurrectDocId);
    await manager.repo.restoreDoc(resurrectDocId);
    await manager.cleanSessionDoc(resurrectSessionId);
    await manager.repo.flush();
    expect(await roostRoomExists(env.client, workspaceId, resurrectStreamId)).toBe(true);

    const checkAdapter = new RepoRoostNativeClient(env.client, workspaceId, fillSeed(0x82));
    cleanups.push(() => checkAdapter.closeAsync());
    expect(
      (await checkAdapter.stream(resurrectStreamId).latestTurnHeaders(10n)).length
    ).toBeGreaterThanOrEqual(1);

    const snapshotSessionId = await manager.createSession(localMachineId, 'builtin', 'claude');
    await manager.repo.upsertDocMeta(getSessionRoomId(snapshotSessionId), {
      historyBackend: 'roost',
    });
    const snapDoc = await manager.getOrCreateSessionDoc(snapshotSessionId, { skipAutoRead: true });
    const snapBackend = await createSessionBackend(snapDoc);
    await snapBackend.appendUserTurn({
      id: 'u-snapshot-1',
      role: 'user',
      timestamp: '2026-12-08T00:03:00.000Z',
      status: 'handled',
      items: [{ type: 'text', text: 'transient snapshot read' }],
      fileDiff: [],
    });
    await manager.cleanSessionDoc(snapshotSessionId);
    const closedSnapshot = await manager.getSessionHistorySnapshot(snapshotSessionId);
    expect(closedSnapshot.map((t) => t.id)).toEqual(['u-snapshot-1']);
  }, 60_000);

  it('backfills real partial tail-join replicas across all roost-node-session read/write surfaces (plaintext and encrypted) and fails closed on transport outage', async () => {
    const streams = await startRealStreamsServer(['lody', 'lody-ec']);
    const hostA = await openRealNativeHost('backfill-a');
    const hostB = await openRealNativeHost('backfill-b');

    const plainWs = 'ws-slice3-backfill-plain' as WorkspaceId;
    const attachPlain = (client: NativeRoostRepoClient) =>
      attachNativeCloudWorkspace({
        client,
        workspaceId: plainWs,
        streamsToken: async () => ({
          token: 'cloud-tok',
          expiresIn: 600,
          gatewayBaseUrl: streams.baseUrl,
          bucketId: 'lody',
        }),
        webSocket: false,
      });
    const plainCloudA = await attachPlain(hostA.client);
    const plainCloudB = await attachPlain(hostB.client);
    cleanups.push(async () => {
      plainCloudA.close();
      plainCloudB.close();
    });

    const adapterA = new RepoRoostNativeClient(hostA.client, plainWs, fillSeed(0x91));
    const adapterB = new RepoRoostNativeClient(hostB.client, plainWs, fillSeed(0x92));
    cleanups.push(() => adapterA.closeAsync());
    cleanups.push(() => adapterB.closeAsync());

    const { manager: mgrA } = await openRealManager(plainWs);
    const sessionId = await mgrA.createSession('machine-backfill-a', 'builtin', 'claude');
    const streamId = getLoroSessionHistoryStreamId(plainWs, sessionId);
    const docA = await mgrA.getOrCreateSessionDoc(sessionId, { skipAutoRead: true });
    const servicesA = await createNativeRoostSessionServices(docA, {
      client: hostA.client,
      workspaceId: plainWs,
      adapter: adapterA,
    });
    cleanups.push(async () => servicesA.dispose?.());

    const totalTurns = 14;
    const bigBody = 'B'.repeat(520 * 1024);
    const mediumBody = 'M'.repeat(24 * 1024);
    for (let i = 0; i < totalTurns; i += 1) {
      await servicesA.sessionData.commands.appendTurn({
        id: `u-${i}`,
        role: 'user',
        timestamp: new Date(1700001000000 + i * 1000).toISOString(),
        status: i === totalTurns - 1 ? 'pending' : 'handled',
        items:
          i === 0
            ? [
                {
                  type: 'goal',
                  threadId: 'goal-thread-0',
                  objective: 'Verify tail-first goal backfill at turn 0',
                  status: 'active',
                },
                { type: 'text', text: `turn-0:${mediumBody}` },
              ]
            : [{ type: 'text', text: i === 2 ? `BIG:${bigBody}` : `turn-${i}:${mediumBody}` }],
        fileDiff: [],
      });
    }
    expect(await servicesA.waitUntilSynced!({ timeoutMs: 15_000 })).toBe(true);
    await servicesA.dispose?.();
    await mgrA.cleanUp({ fast: false, preserveSessionStatus: true });

    const { manager: mgrB } = await openRealManager(plainWs);
    await mgrB.repo.upsertDocMeta(getSessionRoomId(sessionId), {
      id: sessionId,
      machineId: 'machine-backfill-b' as MachineId,
    });
    const docB = await mgrB.getOrCreateSessionDoc(sessionId, { skipAutoRead: true });
    const openFreshPartialB = async (remotePeerWrite = false, expectedMinTotal = totalTurns) => {
      await adapterB.purgeStream(streamId);
      expect(await adapterB.syncStream(streamId, { pullOnly: true, timeoutMs: 15_000 })).toBe(true);
      const tailHeaders = await adapterB.stream(streamId).latestTurnHeaders(50n);
      expect(tailHeaders.length).toBeLessThan(expectedMinTotal);
      return await createNativeRoostSessionServices(docB, {
        client: hostB.client,
        workspaceId: plainWs,
        adapter: adapterB,
        remotePeerWrite,
      });
    };

    {
      const svc = await openFreshPartialB();
      try {
        const goal = await svc.readLatestGoal();
        expect(goal?.objective).toBe('Verify tail-first goal backfill at turn 0');
      } finally {
        await svc.dispose?.();
      }
      const svc2 = await openFreshPartialB();
      try {
        const insp = await svc2.readHistoryInspection!({ kind: 'readLatestGoal' });
        expect(insp.success).toBe(true);
        if (insp.success) {
          expect((insp.result as { objective?: string } | null)?.objective).toBe(
            'Verify tail-first goal backfill at turn 0'
          );
        }
      } finally {
        await svc2.dispose?.();
      }
    }

    {
      const svcCount = await openFreshPartialB();
      try {
        expect(await svcCount.sessionData.history.count()).toBe(totalTurns);
      } finally {
        await svcCount.dispose?.();
      }

      const svcAt = await openFreshPartialB();
      try {
        const at0 = await svcAt.sessionData.history.readAt(0);
        expect(at0.state).toBe('ready');
        if (at0.state === 'ready') expect(at0.turn.id).toBe('u-0');
      } finally {
        await svcAt.dispose?.();
      }

      const svcRange = await openFreshPartialB();
      try {
        expect(
          (await svcRange.sessionData.history.readRange(1, 5)).map((r) =>
            r.state === 'ready' ? r.turn.id : undefined
          )
        ).toEqual(['u-1', 'u-2', 'u-3', 'u-4']);
      } finally {
        await svcRange.dispose?.();
      }
    }

    {
      const svcOldest = await openFreshPartialB();
      try {
        const oldest = await svcOldest.sessionData.history.readOldestDirectoryPage!(3);
        expect(oldest.rows.map((r) => r.turnId)).toEqual(['u-0', 'u-1', 'u-2']);
      } finally {
        await svcOldest.dispose?.();
      }

      const svcOlder = await openFreshPartialB();
      try {
        const older = await svcOlder.sessionData.history.readOlderDirectoryPage!('id:u-4', 4);
        expect(older.rows.map((r) => r.turnId)).toEqual(['u-0', 'u-1', 'u-2', 'u-3']);
      } finally {
        await svcOlder.dispose?.();
      }

      const svcNewer = await openFreshPartialB();
      try {
        const newer = await svcNewer.sessionData.history.readNewerDirectoryPage!('id:u-1', 4);
        expect(newer.rows.map((r) => r.turnId)).toEqual(['u-2', 'u-3', 'u-4', 'u-5']);
      } finally {
        await svcNewer.dispose?.();
      }

      const svcOrder = await openFreshPartialB();
      try {
        expect(await svcOrder.sessionData.history.compareTurnOrder!('u-0', 'u-13')).toBe(-1);
      } finally {
        await svcOrder.dispose?.();
      }
    }

    {
      const svcDispatch = await openFreshPartialB();
      try {
        const dispatch = await svcDispatch.readDispatchHistory!(['u-0', 'u-13']);
        expect(dispatch.map((e) => e.id)).toEqual(['u-0', 'u-13']);
      } finally {
        await svcDispatch.dispose?.();
      }

      const svcSelection = await openFreshPartialB();
      try {
        const selection = await svcSelection.readDispatchSelection!(['u-0', 'u-13']);
        expect(selection.history.map((e) => e.id)).toEqual(['u-0', 'u-13']);
      } finally {
        await svcSelection.dispose?.();
      }

      const svcQuery = await openFreshPartialB();
      try {
        const rows = await svcQuery.readHistoryQuery({ transcriptVisibility: true });
        expect(rows).toHaveLength(totalTurns);
        const snap = await svcQuery.readHistoryInspection!({
          kind: 'readQuerySnapshot',
          transcriptVisibility: true,
        });
        expect(snap.success).toBe(true);
      } finally {
        await svcQuery.dispose?.();
      }
    }

    {
      const svcEdit = await openFreshPartialB();
      try {
        const activeGoalReject = await svcEdit.sessionData.commands.replaceEditableTail({
          expectedUserTurnId: 'u-13',
          expectedForkTurnId: undefined,
          operationId: 'op-backfill-active-goal',
          replacement: {
            id: 'u-13-blocked',
            role: 'user',
            timestamp: new Date(1700001014000).toISOString(),
            status: 'pending',
            items: [
              { type: 'text', text: 'blocked by turn-0 active goal discovered via backfill' },
            ],
            fileDiff: [],
          },
        });
        expect(activeGoalReject).toEqual({
          status: 'rejected',
          reason: { code: 'active_goal' },
        });
        expect(await svcEdit.sessionData.history.count()).toBe(totalTurns);
      } finally {
        await svcEdit.dispose?.();
      }

      const svcReplace = await openFreshPartialB();
      try {
        await svcReplace.sessionData.commands.replaceTurn('u-0', {
          id: 'u-0',
          role: 'user',
          timestamp: new Date(1700001000000).toISOString(),
          status: 'handled',
          items: [{ type: 'text', text: 'replaced-turn-0-after-backfill' }],
          fileDiff: [],
        });
        const r0 = await svcReplace.sessionData.history.readTurn('u-0');
        expect(r0.state).toBe('ready');
        if (r0.state === 'ready') {
          expect(r0.turn.items).toEqual([{ type: 'text', text: 'replaced-turn-0-after-backfill' }]);
        }
        await svcReplace.sessionData.commands.appendTurn({
          id: 'a-13-fork-anchor',
          role: 'assistant',
          userTurnId: 'u-13',
          acpTurnId: 'acp-turn-13',
          finished: true,
          timestamp: new Date(1700001014500).toISOString(),
          items: [{ type: 'text', text: 'finished assistant reply before editable tail' }],
          fileDiff: [],
        });
        await svcReplace.sessionData.commands.appendTurn({
          id: 'u-14-local',
          role: 'user',
          timestamp: new Date(1700001015000).toISOString(),
          status: 'pending',
          items: [{ type: 'text', text: 'editable-local-tail' }],
          fileDiff: [],
        });
        const editResult = await svcReplace.sessionData.commands.replaceEditableTail({
          expectedUserTurnId: 'u-14-local',
          expectedForkTurnId: 'acp-turn-13',
          operationId: 'op-backfill-edit-14',
          replacement: {
            id: 'u-14-edited',
            role: 'user',
            timestamp: new Date(1700001016000).toISOString(),
            status: 'pending',
            items: [{ type: 'text', text: 'edited-tail-after-backfill' }],
            fileDiff: [],
          },
        });
        expect(editResult.status).toBe('accepted');
        expect(await svcReplace.sessionData.history.count()).toBe(totalTurns + 2);
        expect(await svcReplace.waitUntilSynced!({ timeoutMs: 15_000 })).toBe(true);
      } finally {
        await svcReplace.dispose?.();
      }
    }

    {
      const svcOutage = await openFreshPartialB(true, totalTurns + 4);
      const deadServer = createServer();
      await new Promise<void>((resolve) => deadServer.listen(0, '127.0.0.1', resolve));
      const deadPort = (deadServer.address() as AddressInfo).port;
      await new Promise<void>((resolve) => deadServer.close(() => resolve()));
      await hostB.client.configureRemote(plainWs, {
        remote_id: NATIVE_CLOUD_REMOTE_ID,
        base_url: `http://127.0.0.1:${deadPort}`,
        bucket: 'lody',
        encrypted: false,
        paused: false,
        routes: withNativeRoostRoute(plainWs, [], true),
      });
      try {
        await expect(svcOutage.sessionData.history.count()).rejects.toThrow();
        await expect(svcOutage.sessionData.history.readAll()).rejects.toThrow();
        await expect(
          svcOutage.sessionData.history.readLatestDirectoryPage!(totalTurns)
        ).rejects.toThrow();
      } finally {
        await svcOutage.dispose?.();
      }
    }

    const encWs = 'ws-slice3-backfill-e2ee' as WorkspaceId;
    const epoch0Key = new Uint8Array(32).fill(0x6d);
    const { owner, peer, genesis } = await Effect.runPromise(
      makeRoostTestLedger(51, epoch0Key, 52)
    );
    const ownerP384 = wasmP384Key(fillSeed(51), 'device')!;
    const peerP384 = wasmP384Key(fillSeed(52), 'device')!;
    const genesisBytes = genesis.toBytes();
    const genesisHex = Buffer.from(genesisBytes).toString('hex');
    const writerA = `machine:${Buffer.from(owner.raw).toString('hex')}`;
    const writerB = `machine:${Buffer.from(peer!.raw).toString('hex')}`;
    const admittedDevices = [
      { deviceId: owner.deviceId.toBytes(), publicKey: owner.bundle.signingPublicKey },
      { deviceId: peer!.deviceId.toBytes(), publicKey: peer!.bundle.signingPublicKey },
    ];
    const attachEnc = (
      host: Awaited<ReturnType<typeof openRealNativeHost>>,
      writer: string,
      deviceId: Uint8Array,
      pkcs8: Uint8Array
    ) =>
      attachNativeEncryptedWorkspace({
        client: host.client,
        workspaceId: encWs,
        genesisHash: genesisHex,
        writer,
        contentToken: async () => ({
          token: 'e2ee-tok',
          bucketId: 'lody-ec',
          gatewayBaseUrl: streams.baseUrl,
          expiresIn: 600,
        }),
        syncKeyring: async () => {
          await host.client.keyringConfigure(encWs, genesisBytes, { contentVersion: 1 });
          await host.client.keyringAdmitDevices(encWs, admittedDevices);
          await host.client.keyringInstallEpoch(encWs, 0, epoch0Key);
          await host.client.keyringSetDeviceSigner(encWs, writer, deviceId, pkcs8);
          await host.client.keyringSetSealEpoch(encWs, 0);
          return { mayWrite: true };
        },
        pendingWipe: nativePendingWipeMarker(host.dataDir, encWs),
        identities: nativeLocalIdentities(host.dataDir, encWs),
        webSocket: false,
      });
    const encHandleA = await attachEnc(hostA, writerA, owner.deviceId.toBytes(), ownerP384.pkcs8);
    const encHandleB = await attachEnc(hostB, writerB, peer!.deviceId.toBytes(), peerP384.pkcs8);
    cleanups.push(async () => {
      encHandleA.close();
      encHandleB.close();
    });
    await waitForCondition(() => nativeNamespaceRemote(hostA.client, encWs) !== undefined);
    await waitForCondition(() => nativeNamespaceRemote(hostB.client, encWs) !== undefined);

    const encAdapterA = new RepoRoostNativeClient(hostA.client, encWs, fillSeed(0x93));
    const encAdapterB = new RepoRoostNativeClient(hostB.client, encWs, fillSeed(0x94));
    cleanups.push(() => encAdapterA.closeAsync());
    cleanups.push(() => encAdapterB.closeAsync());

    const encSessionId = 'session-enc-backfill' as SessionId;
    const encStreamId = getLoroSessionHistoryStreamId(encWs, encSessionId);
    const { manager: encMgrA } = await openRealManager(encWs);
    const encDocA = await encMgrA.getOrCreateSessionDoc(encSessionId, { skipAutoRead: true });
    const encSvcA = await createNativeRoostSessionServices(encDocA, {
      client: hostA.client,
      workspaceId: encWs,
      adapter: encAdapterA,
    });

    const totalEncTurns = 6;
    for (let i = 0; i < totalEncTurns; i += 1) {
      const body = i >= 1 && i <= 3 ? randomBytes(120 * 1024).toString('hex') : `enc-small-${i}`;
      await encSvcA.sessionData.commands.appendTurn({
        id: `enc-${i}`,
        role: 'user',
        timestamp: new Date(1700002000000 + i * 1000).toISOString(),
        status: 'handled',
        items: [{ type: 'text', text: body }],
        fileDiff: [],
      });
      expect(await encSvcA.waitUntilSynced!({ timeoutMs: 15_000 })).toBe(true);
    }
    await encSvcA.dispose?.();
    await encMgrA.cleanUp({ fast: false, preserveSessionStatus: true });

    expect(await encAdapterB.syncStream(encStreamId, { pullOnly: true, timeoutMs: 15_000 })).toBe(
      true
    );
    expect((await encAdapterB.stream(encStreamId).latestTurnHeaders(20n)).length).toBeLessThan(
      totalEncTurns
    );

    const { manager: encMgrB } = await openRealManager(encWs);
    const encDocB = await encMgrB.getOrCreateSessionDoc(encSessionId, { skipAutoRead: true });
    const encSvcB = await createNativeRoostSessionServices(encDocB, {
      client: hostB.client,
      workspaceId: encWs,
      adapter: encAdapterB,
      remotePeerWrite: true,
      disableAutoRead: true,
    });
    cleanups.push(async () => encSvcB.dispose?.());

    const allEncTurns = await encSvcB.sessionData.history.readAll();
    expect(allEncTurns.map((t) => t.id)).toEqual([
      'enc-0',
      'enc-1',
      'enc-2',
      'enc-3',
      'enc-4',
      'enc-5',
    ]);
  }, 90_000);

  it('enforces real command-runtime ownership, alive-machine capability, outage best-effort local pull, disableAutoRead, and --offline gates on real LoroDocumentManager and SessionDocument', async () => {
    const streams = await startRealStreamsServer(['lody', 'lody-ec']);
    const env = await setupNativeCliEnvironment('cloud', true);

    const encWs = 'ws-slice3-cmd-e2ee' as WorkspaceId;
    const plainWs = 'ws-slice3-cmd-plain' as WorkspaceId;
    const localMachineId = 'machine-cmd-local' as MachineId;
    const remoteSupportedMachineId = 'machine-cmd-remote-ok' as MachineId;
    const remoteOldMachineId = 'machine-cmd-remote-old' as MachineId;
    const remoteDeletedMachineId = 'machine-cmd-remote-deleted' as MachineId;

    const auth: AuthContext = {
      token: 'cli-tok',
      userId: 'user-cmd-slice3',
      userName: 'Cmd Slice 3',
      userEmail: 'cmd@example.com',
      machineId: localMachineId,
      machineName: 'cmd-host',
    };

    const epoch0Key = new Uint8Array(32).fill(0x7c);
    const { owner, genesis } = await Effect.runPromise(makeRoostTestLedger(61, epoch0Key));
    const ownerP384 = wasmP384Key(fillSeed(61), 'device')!;
    const genesisBytes = genesis.toBytes();
    const genesisHex = Buffer.from(genesisBytes).toString('hex');
    const writer = `machine:${Buffer.from(owner.raw).toString('hex')}`;
    const admittedDevices = [
      { deviceId: owner.deviceId.toBytes(), publicKey: owner.bundle.signingPublicKey },
    ];
    const encRepoDir = await mkdtemp(join(env.tempDir, 'enc-repo-'));

    let e2eeOnline = true;
    let e2eeGatewayUrl = streams.baseUrl;
    let e2eeHandle: Awaited<ReturnType<typeof attachNativeEncryptedWorkspace>> | undefined;
    const encryptedWorkspace = {
      content: { mode: 'plaintext' as const },
      bucketId: () => 'lody-ec',
      refresh: async () => {
        await e2eeHandle?.refresh();
      },
      close: async () => {
        e2eeHandle?.close();
      },
      repositoryDirectory: encRepoDir,
      attachmentToken: async () => 'att-tok',
      signMachineInput: async () => 'sig',
      signScheduleDeclaration: async () => 'sig',
      authorizeMachineTarget: () => Effect.succeed(true),
      authorizeSessionTarget: () => Effect.succeed(true),
      requestFeature: async () => null,
      resolveVerifiedExecutionOriginal: () => Effect.succeed(undefined),
      attachNativeEngine: async (
        client: Parameters<typeof attachNativeEncryptedWorkspace>[0]['client'],
        dataDir: string
      ) => {
        e2eeHandle = await attachNativeEncryptedWorkspace({
          client,
          workspaceId: encWs,
          genesisHash: genesisHex,
          writer,
          contentToken: async () => {
            if (!e2eeOnline) throw new Error('e2ee_backend_outage');
            return {
              token: 'e2ee-tok',
              bucketId: 'lody-ec',
              gatewayBaseUrl: e2eeGatewayUrl,
              expiresIn: 600,
            };
          },
          syncKeyring: async () => {
            await client.keyringConfigure(encWs, genesisBytes, { contentVersion: 1 });
            await client.keyringAdmitDevices(encWs, admittedDevices);
            await client.keyringInstallEpoch(encWs, 0, epoch0Key);
            await client.keyringSetDeviceSigner(
              encWs,
              writer,
              owner.deviceId.toBytes(),
              ownerP384.pkcs8
            );
            await client.keyringSetSealEpoch(encWs, 0);
            return { mayWrite: true };
          },
          pendingWipe: nativePendingWipeMarker(dataDir, encWs),
          identities: nativeLocalIdentities(dataDir, encWs),
          webSocket: false,
        });
      },
    };

    const encManager = await LoroDocumentManager.create(encWs, auth.userId, env.logger, {
      attachRemoteOnCreate: false,
      attachCloudEphemeralSinks: false,
      encryptedWorkspace,
      streamsTokens: null,
      cloudBilling: null,
      localMachineId,
    });
    cleanups.push(() => encManager.cleanUp({ fast: false, preserveSessionStatus: true }));
    expect(encManager.hasNativeRoostHistory()).toBe(true);
    expect(encManager.isEncryptedWorkspace()).toBe(true);
    await waitForCondition(() => nativeNamespaceRemote(env.client, encWs) !== undefined);

    await encManager.repo.upsertDocMeta(getMachineRoomId(localMachineId), {
      id: localMachineId,
      name: 'Local E2EE Machine',
      protocolCapabilities: {
        [MACHINE_PROTOCOL_CAPABILITIES.sessionHistory]: SESSION_HISTORY_PROTOCOL_VERSION,
        [MACHINE_PROTOCOL_CAPABILITIES.e2eeRoostStreams]: 1,
      },
    } as Partial<MachineMeta>);
    await encManager.repo.upsertDocMeta(getMachineRoomId(remoteSupportedMachineId), {
      id: remoteSupportedMachineId,
      name: 'Remote Supported E2EE Machine',
      protocolCapabilities: {
        [MACHINE_PROTOCOL_CAPABILITIES.sessionHistory]: SESSION_HISTORY_PROTOCOL_VERSION,
        [MACHINE_PROTOCOL_CAPABILITIES.e2eeRoostStreams]: 1,
      },
    } as Partial<MachineMeta>);
    await encManager.repo.upsertDocMeta(getMachineRoomId(remoteOldMachineId), {
      id: remoteOldMachineId,
      name: 'Remote Old Machine',
      protocolCapabilities: {
        [MACHINE_PROTOCOL_CAPABILITIES.sessionHistory]: SESSION_HISTORY_PROTOCOL_VERSION,
      },
    } as Partial<MachineMeta>);
    await encManager.repo.upsertDocMeta(getMachineRoomId(remoteDeletedMachineId), {
      id: remoteDeletedMachineId,
      name: 'Deleted Remote Machine',
      protocolCapabilities: {
        [MACHINE_PROTOCOL_CAPABILITIES.sessionHistory]: SESSION_HISTORY_PROTOCOL_VERSION,
        [MACHINE_PROTOCOL_CAPABILITIES.e2eeRoostStreams]: 1,
      },
    } as Partial<MachineMeta>);
    await encManager.repo.deleteDoc(getMachineRoomId(remoteDeletedMachineId));

    const createEncRoostSession = async (ownerMachine: MachineId) => {
      const sid = await encManager.createSession(ownerMachine, 'builtin', 'claude');
      await encManager.repo.upsertDocMeta(getSessionRoomId(sid), { historyBackend: 'roost' });
      return sid;
    };

    const localEncSid = await createEncRoostSession(localMachineId);
    const remoteSupportedSid = await createEncRoostSession(remoteSupportedMachineId);
    const remoteOldSid = await createEncRoostSession(remoteOldMachineId);
    const remoteDeletedSid = await createEncRoostSession(remoteDeletedMachineId);

    for (const sid of [localEncSid, remoteSupportedSid, remoteDeletedSid]) {
      const doc = await encManager.getOrCreateSessionDoc(sid, { skipAutoRead: true });
      const svc = await encManager.createNativeRoostSessionServices(doc, {
        remotePeerWrite: false,
        disableAutoRead: true,
      });
      await svc.sessionData.commands.appendTurn({
        id: `unread-${sid}`,
        role: 'user',
        timestamp: '2026-12-08T01:00:00.000Z',
        status: 'pending',
        read: false,
        items: [{ type: 'text', text: `initial-${sid}` }],
        fileDiff: [],
      });
      expect(await svc.waitUntilSynced!({ timeoutMs: 15_000 })).toBe(true);
      await svc.dispose?.();
    }

    await expect(
      encManager.getOrCreateSessionDoc(remoteOldSid, { skipAutoRead: true })
    ).rejects.toThrow(/Update Lody on the conversation machine to use encrypted Roost history/);
    {
      const daemonDeletedDoc = await encManager.getOrCreateSessionDoc(remoteDeletedSid, {
        skipAutoRead: true,
      });
      const daemonDeletedBackend = await createSessionBackend(daemonDeletedDoc);
      expect((await daemonDeletedBackend.readHistory()).map((t) => t.id)).toEqual([
        `unread-${remoteDeletedSid}`,
      ]);
      const daemonSnap = await daemonDeletedBackend.captureForkSnapshot();
      await expect(daemonDeletedBackend.importForkHistory(daemonSnap, [])).rejects.toThrow(
        /Update Lody on the conversation machine to use encrypted Roost history/
      );
      await encManager.cleanUp({ fast: false, preserveSessionStatus: true });
    }

    let activeEncCmdFactory!: SessionBackendFactory;
    let encCmdManager!: LoroDocumentManager;
    encCmdManager = await LoroDocumentManager.create(encWs, auth.userId, env.logger, {
      attachRemoteOnCreate: false,
      attachCloudEphemeralSinks: false,
      encryptedWorkspace,
      streamsTokens: null,
      cloudBilling: null,
      localMachineId,
      sessionHistoryFactory: (doc, meta) => activeEncCmdFactory(doc, meta),
    });
    cleanups.push(() => encCmdManager.cleanUp({ fast: false, preserveSessionStatus: true }));
    await waitForCondition(() => nativeNamespaceRemote(env.client, encWs) !== undefined);

    const onlineEncCmdFactory = createCommandSessionHistoryFactory(
      () => encCmdManager,
      auth,
      encWs,
      undefined,
      { offline: false }
    );
    const offlineEncCmdFactory = createCommandSessionHistoryFactory(
      () => encCmdManager,
      auth,
      encWs,
      undefined,
      { offline: true }
    );

    {
      activeEncCmdFactory = onlineEncCmdFactory;
      const doc = await encCmdManager.getOrCreateSessionDoc(remoteSupportedSid, {
        skipAutoRead: false,
      });
      const backend = await createSessionBackend(doc);
      const history = await backend.readHistory();
      expect(history).toHaveLength(1);
      expect(history[0]!.read).toBe(false);
      await backend.appendUserTurn({
        id: 'u-remote-peer-write',
        role: 'user',
        timestamp: '2026-12-08T01:01:00.000Z',
        status: 'pending',
        items: [{ type: 'text', text: 'authorized remote encrypted write' }],
        fileDiff: [],
      });
      expect((await backend.readHistory()).map((t) => t.id)).toEqual([
        `unread-${remoteSupportedSid}`,
        'u-remote-peer-write',
      ]);
      await encCmdManager.cleanSessionDoc(remoteSupportedSid);
    }

    {
      activeEncCmdFactory = onlineEncCmdFactory;
      await expect(
        encCmdManager.getOrCreateSessionDoc(remoteOldSid, { skipAutoRead: true })
      ).rejects.toThrow(/Update Lody on the conversation machine to use encrypted Roost history/);
    }

    {
      activeEncCmdFactory = onlineEncCmdFactory;
      const doc = await encCmdManager.getOrCreateSessionDoc(remoteDeletedSid, {
        skipAutoRead: true,
      });
      const backend = await createSessionBackend(doc);
      const archived = await backend.readHistory();
      expect(archived.map((t) => t.id)).toEqual([`unread-${remoteDeletedSid}`]);
      await expect(
        backend.appendUserTurn({
          id: 'u-deleted-owner-blocked',
          role: 'user',
          timestamp: '2026-12-08T01:02:00.000Z',
          status: 'pending',
          items: [{ type: 'text', text: 'must reject write to deleted owner' }],
          fileDiff: [],
        })
      ).rejects.toThrow(/Update Lody on the conversation machine to use encrypted Roost history/);
      const snap = await backend.captureForkSnapshot();
      await expect(backend.importForkHistory(snap, [])).rejects.toThrow(
        /Update Lody on the conversation machine to use encrypted Roost history/
      );
      await encCmdManager.cleanSessionDoc(remoteDeletedSid);
    }

    {
      const deadServer = createServer();
      await new Promise<void>((resolve) => deadServer.listen(0, '127.0.0.1', resolve));
      const deadPort = (deadServer.address() as AddressInfo).port;
      await new Promise<void>((resolve) => deadServer.close(() => resolve()));
      e2eeGatewayUrl = `http://127.0.0.1:${deadPort}`;
      await e2eeHandle!.setHalted(true);
      await e2eeHandle!.setHalted(false);
      await waitForCondition(() => nativeNamespaceRemote(env.client, encWs) !== undefined);
      e2eeOnline = false;

      activeEncCmdFactory = onlineEncCmdFactory;
      const localDoc = await encCmdManager.getOrCreateSessionDoc(localEncSid, {
        skipAutoRead: true,
      });
      const localBackend = await createSessionBackend(localDoc);
      expect((await localBackend.readHistory()).map((t) => t.id)).toEqual([
        `unread-${localEncSid}`,
      ]);
      await localBackend.appendUserTurn({
        id: 'u-local-during-outage',
        role: 'user',
        timestamp: '2026-12-08T01:03:00.000Z',
        status: 'pending',
        items: [{ type: 'text', text: 'local encrypted write during outage' }],
        fileDiff: [],
      });
      expect((await localBackend.readHistory()).map((t) => t.id)).toEqual([
        `unread-${localEncSid}`,
        'u-local-during-outage',
      ]);
      await encCmdManager.cleanSessionDoc(localEncSid);
    }

    {
      activeEncCmdFactory = offlineEncCmdFactory;
      const localDoc = await encCmdManager.getOrCreateSessionDoc(localEncSid, {
        skipAutoRead: true,
      });
      const offlineLocal = await createSessionBackend(localDoc);
      expect((await offlineLocal.readHistory()).length).toBe(2);
      await encCmdManager.cleanSessionDoc(localEncSid);

      await expect(
        encCmdManager.getOrCreateSessionDoc(remoteSupportedSid, { skipAutoRead: true })
      ).rejects.toThrow(/requires a session owned by this machine/);
    }

    let activePlainCmdFactory!: SessionBackendFactory;
    let plainOfflineManager!: LoroDocumentManager;
    plainOfflineManager = await LoroDocumentManager.create(plainWs, auth.userId, env.logger, {
      attachRemoteOnCreate: false,
      offline: true,
      attachCloudEphemeralSinks: false,
      streamsTokens: undefined,
      cloudBilling: null,
      localMachineId,
      sessionHistoryFactory: (doc, meta) => activePlainCmdFactory(doc, meta),
    });
    cleanups.push(() => plainOfflineManager.cleanUp({ fast: false, preserveSessionStatus: true }));
    expect(plainOfflineManager.hasNativeRoostHistory()).toBe(true);
    expect(nativeNamespaceRemote(env.client, plainWs)).toBeUndefined();

    await plainOfflineManager.repo.upsertDocMeta(getMachineRoomId(remoteOldMachineId), {
      id: remoteOldMachineId,
      name: 'Stage 1 Plain Machine',
      protocolCapabilities: {
        [MACHINE_PROTOCOL_CAPABILITIES.sessionHistory]: SESSION_HISTORY_PROTOCOL_VERSION,
      },
    } as Partial<MachineMeta>);

    const plainLocalSid = await plainOfflineManager.createSession(
      localMachineId,
      'builtin',
      'claude'
    );
    await plainOfflineManager.repo.upsertDocMeta(getSessionRoomId(plainLocalSid), {
      historyBackend: 'roost',
    });
    const plainRemoteSid = await plainOfflineManager.createSession(
      remoteOldMachineId,
      'builtin',
      'claude'
    );
    await plainOfflineManager.repo.upsertDocMeta(getSessionRoomId(plainRemoteSid), {
      historyBackend: 'roost',
    });

    const plainOfflineFactory = createCommandSessionHistoryFactory(
      () => plainOfflineManager,
      auth,
      plainWs,
      undefined,
      { offline: true }
    );
    const plainOnlineFactory = createCommandSessionHistoryFactory(
      () => plainOfflineManager,
      auth,
      plainWs,
      undefined,
      { offline: false }
    );

    activePlainCmdFactory = plainOfflineFactory;
    const plainLocalDoc = await plainOfflineManager.getOrCreateSessionDoc(plainLocalSid, {
      skipAutoRead: true,
    });
    const plainLocalBackend = await createSessionBackend(plainLocalDoc);
    await plainLocalBackend.appendUserTurn({
      id: 'u-plain-offline-local',
      role: 'user',
      timestamp: '2026-12-08T01:05:00.000Z',
      status: 'pending',
      items: [{ type: 'text', text: 'plaintext local offline write' }],
      fileDiff: [],
    });
    expect((await plainLocalBackend.readHistory()).map((t) => t.id)).toEqual([
      'u-plain-offline-local',
    ]);

    await expect(
      plainOfflineManager.getOrCreateSessionDoc(plainRemoteSid, { skipAutoRead: true })
    ).rejects.toThrow(/--offline/);

    activePlainCmdFactory = plainOnlineFactory;
    const plainRemoteDoc = await plainOfflineManager.getOrCreateSessionDoc(plainRemoteSid, {
      skipAutoRead: true,
    });
    const plainRemoteRpcBackend = await createSessionBackend(plainRemoteDoc);
    await expect(plainRemoteRpcBackend.readHistory()).rejects.toThrow(
      /Cloud history authorization is unavailable/
    );
  }, 60_000);

  it('prevents wipe resurrection across queued writeBatchRaw, inFlightEnsures, and closeAsync', async () => {
    const host = await openRealNativeHost('wipe-resurrect-race');
    const ws = 'ws-wipe-resurrect-race' as WorkspaceId;
    const streamId = getLoroSessionHistoryStreamId(ws, 'sess-wipe-race' as SessionId);
    const seed = new Uint8Array(32).fill(0x61);

    const { setNativeNamespaceEncryption, setNativeWriterState, setNativeNamespaceWriter } =
      await import('@lody/shared/node/native-repo');
    setNativeNamespaceEncryption(host.client, ws, 'encrypted');
    setNativeNamespaceWriter(host.client, ws, 'device:a');
    setNativeWriterState(host.client, ws, 'bound');

    const adapter = new RepoRoostNativeClient(host.client, ws, seed, { expectsCloudSync: false });
    cleanups.push(() => adapter.closeAsync());
    const stream = adapter.stream(streamId);
    await stream.create([], encodeRoostContentText('before-wipe'));
    const nsFile = namespaceFilePath(host.dataDir, ws);
    expect(existsSync(nsFile)).toBe(true);

    setNativeWriterState(host.client, ws, 'pending');
    const queuedWrite = stream.create([], encodeRoostContentText('must-not-resurrect-after-wipe'));
    await new Promise((resolve) => setTimeout(resolve, 40));

    adapter.close();
    await finishNativeWipe({
      client: host.client,
      workspaceId: ws,
      pendingWipe: nativePendingWipeMarker(host.dataDir, ws),
      identities: nativeLocalIdentities(host.dataDir, ws),
    });
    expect(existsSync(nsFile)).toBe(false);

    setNativeWriterState(host.client, ws, 'bound');
    await expect(queuedWrite).rejects.toThrow(/closed|halted/i);
    expect(existsSync(nsFile)).toBe(false);
  }, 30_000);

  it('allows syncStream({ pullOnly: true }) when remote has sticky retrying/auth_required health', async () => {
    const bucket = 'lody';
    const streams = await startRealStreamsServer([bucket]);
    const upstream = new URL(streams.baseUrl);
    let failWritesStatus: number | null = null;
    const proxy = createServer((req, res) => {
      if (failWritesStatus !== null && req.method !== 'GET' && req.method !== 'HEAD') {
        res.writeHead(failWritesStatus);
        res.end('simulated write failure');
        return;
      }
      const forward = httpRequest(
        {
          host: upstream.hostname,
          port: upstream.port,
          method: req.method,
          path: req.url,
          headers: req.headers,
        },
        (reply) => {
          res.writeHead(reply.statusCode ?? 502, reply.headers);
          reply.pipe(res);
        }
      );
      forward.on('error', () => res.destroy());
      req.pipe(forward);
    });
    await new Promise<void>((resolve) => proxy.listen(0, '127.0.0.1', resolve));
    cleanups.push(
      () => new Promise<void>((resolve) => proxy.close(() => resolve()).closeAllConnections())
    );
    const proxyUrl = `http://127.0.0.1:${(proxy.address() as AddressInfo).port}`;

    const hostA = await openRealNativeHost('sticky-pull-a');
    const hostB = await openRealNativeHost('sticky-pull-b');
    const ws = 'ws-sticky-pull' as WorkspaceId;
    const streamId = getLoroSessionHistoryStreamId(ws, 'sess-sticky-pull' as SessionId);

    const cloudA = await attachNativeCloudWorkspace({
      client: hostA.client,
      workspaceId: ws,
      streamsToken: async () => ({
        token: 'tok-a',
        expiresIn: 300,
        gatewayBaseUrl: proxyUrl,
        bucketId: bucket,
      }),
      webSocket: false,
    });
    cleanups.push(async () => cloudA.close());
    const cloudB = await attachNativeCloudWorkspace({
      client: hostB.client,
      workspaceId: ws,
      streamsToken: async () => ({
        token: 'tok-b',
        expiresIn: 300,
        gatewayBaseUrl: streams.baseUrl,
        bucketId: bucket,
      }),
      webSocket: false,
    });
    cleanups.push(async () => cloudB.close());

    const adapterA = new RepoRoostNativeClient(hostA.client, ws, new Uint8Array(32).fill(0x62), {
      expectsCloudSync: true,
    });
    const adapterB = new RepoRoostNativeClient(hostB.client, ws, new Uint8Array(32).fill(0x63), {
      expectsCloudSync: true,
    });
    cleanups.push(
      () => adapterA.closeAsync(),
      () => adapterB.closeAsync()
    );

    const bTurn = await adapterB.stream(streamId).create([], encodeRoostContentText('from-peer-b'));
    await adapterB.stream(streamId).seal(bTurn.updates[0]!.turnId, 1n);
    expect(await adapterB.syncStream(streamId)).toBe(true);

    failWritesStatus = 503;
    const aTurn = await adapterA.stream(streamId).create([], encodeRoostContentText('local-a'));
    await adapterA.stream(streamId).seal(aTurn.updates[0]!.turnId, 1n);
    expect(await adapterA.syncStream(streamId, { timeoutMs: 2_000 })).toBe(false);

    const statuses = await hostA.client.getRemoteStatus(ws, NATIVE_CLOUD_REMOTE_ID);
    expect(statuses[0]?.health).toBe('retrying');

    expect(await adapterA.syncStream(streamId, { pullOnly: true })).toBe(true);
    const headersOnA = await adapterA.stream(streamId).turnHeadersAfter(null, 10n);
    expect(headersOnA.length).toBe(2);
  }, 60_000);

  it('rejects non-outage protocol errors in fetchOlder and detects missing parents beyond oldest[0]', async () => {
    const bucket = 'lody';
    const streams = await startRealStreamsServer([bucket]);
    const hostA = await openRealNativeHost('fetch-older-strict-a');
    const hostB = await openRealNativeHost('fetch-older-strict-b');
    const ws = 'ws-fetch-older-strict' as WorkspaceId;
    const streamId = getLoroSessionHistoryStreamId(ws, 'sess-strict' as SessionId);

    const adapterA = new RepoRoostNativeClient(hostA.client, ws, new Uint8Array(32).fill(0x64), {
      expectsCloudSync: true,
    });
    const adapterB = new RepoRoostNativeClient(hostB.client, ws, new Uint8Array(32).fill(0x65), {
      expectsCloudSync: true,
    });
    cleanups.push(
      () => adapterA.closeAsync(),
      () => adapterB.closeAsync()
    );

    const sA = adapterA.stream(streamId);
    const perm0 = (await sA.create([], encodeRoostContentText('root-permission-or-state')))
      .updates[0]!.turnId;
    await sA.seal(perm0, 1n);
    const turn0 = (await sA.create([], encodeRoostContentText('missing-parent-turn0'))).updates[0]!
      .turnId;
    await sA.seal(turn0, 1n);
    const turn0Header = await sA.readTurnHeader(turn0);
    expect(turn0Header.kind).toBe('found');
    if (turn0Header.kind !== 'found' || !turn0Header.turn.sealed) {
      throw new Error('expected sealed turn0');
    }
    const turn1 = (
      await sA.create(
        [{ id: turn0, hash: turn0Header.turn.sealed }],
        encodeRoostContentText('child-with-missing-parent')
      )
    ).updates[0]!.turnId;
    await sA.seal(turn1, 1n);

    const bPerm0 = await sA.exportUpdates(perm0, 0n, 16n);
    const bTurn1 = await sA.exportUpdates(turn1, 0n, 16n);
    await hostB.client.createRoom(ws, { kind: 'roost_stream', id: streamId }, 'plaintext');
    await hostB.client.importRoomState(
      ws,
      { kind: 'roost_stream', id: streamId },
      {
        updates: [bPerm0, bTurn1],
        enqueueOutbox: false,
      }
    );

    const fetchOlderB = createNativeRoostFetchOlderHistory({
      client: hostB.client,
      workspaceId: ws,
      adapter: adapterB,
      remotePeerWrite: false,
    });
    await expect(fetchOlderB(streamId)).rejects.toBeInstanceOf(RoostCloudHistoryTransportError);

    const emptyTokStream = getLoroSessionHistoryStreamId(ws, 'sess-empty-tok' as SessionId);
    const cloudEmpty = await attachNativeCloudWorkspace({
      client: hostA.client,
      workspaceId: ws,
      streamsToken: async () => ({
        token: '',
        expiresIn: 300,
        gatewayBaseUrl: streams.baseUrl,
        bucketId: bucket,
      }),
      webSocket: false,
    });
    cleanups.push(async () => cloudEmpty.close());
    const auth401 = createServer((_req, res) => {
      res.writeHead(401);
      res.end();
    });
    await new Promise<void>((resolve) => auth401.listen(0, '127.0.0.1', resolve));
    cleanups.push(
      () => new Promise<void>((resolve) => auth401.close(() => resolve()).closeAllConnections())
    );
    const auth401Url = `http://127.0.0.1:${(auth401.address() as AddressInfo).port}`;
    await hostA.client.configureRemote(ws, {
      remote_id: NATIVE_CLOUD_REMOTE_ID,
      base_url: auth401Url,
      bucket,
      encrypted: false,
      routes: withNativeRoostRoute(ws, [], true),
    });
    setNativeNamespaceRemote(hostA.client, ws, NATIVE_CLOUD_REMOTE_ID);
    const localTurn = (
      await adapterA.stream(emptyTokStream).create([], encodeRoostContentText('ok'))
    ).updates[0]!.turnId;
    await adapterA.stream(emptyTokStream).seal(localTurn, 1n);

    const fetchOlderA = createNativeRoostFetchOlderHistory({
      client: hostA.client,
      workspaceId: ws,
      adapter: adapterA,
      remotePeerWrite: false,
    });
    await expect(fetchOlderA(emptyTokStream)).rejects.toThrow(/empty token|rejected|protocol/i);

    const pendingOnlyStream = getLoroSessionHistoryStreamId(ws, 'sess-pending-only' as SessionId);
    const srcPend = (
      await adapterA.stream(pendingOnlyStream).create([], encodeRoostContentText('pend-0'))
    ).updates[0]!.turnId;
    await adapterA.stream(pendingOnlyStream).seal(srcPend, 1n);
    const seq1Only = await adapterA.stream(pendingOnlyStream).exportUpdates(srcPend, 1n, 1n);
    await hostB.client.createRoom(ws, { kind: 'roost_stream', id: pendingOnlyStream }, 'plaintext');
    await hostB.client.importRoomState(
      ws,
      { kind: 'roost_stream', id: pendingOnlyStream },
      { updates: [seq1Only], enqueueOutbox: false }
    );
    await expect(fetchOlderB(pendingOnlyStream)).rejects.toBeInstanceOf(
      RoostCloudHistoryTransportError
    );

    const tailStream = getLoroSessionHistoryStreamId(ws, 'sess-tail-independent' as SessionId);
    const cloudA2 = await attachNativeCloudWorkspace({
      client: hostA.client,
      workspaceId: ws,
      streamsToken: async () => ({
        token: 'tok-a2',
        expiresIn: 300,
        gatewayBaseUrl: streams.baseUrl,
        bucketId: bucket,
      }),
      webSocket: false,
    });
    cleanups.push(async () => cloudA2.close());
    const bigText = 'X'.repeat(160 * 1024);
    for (let i = 0; i < 3; i += 1) {
      const tid = (await adapterA.stream(tailStream).create([], encodeRoostContentText(bigText)))
        .updates[0]!.turnId;
      await adapterA.stream(tailStream).seal(tid, 1n);
    }
    expect(await adapterA.syncStream(tailStream)).toBe(true);

    const cloudB2 = await attachNativeCloudWorkspace({
      client: hostB.client,
      workspaceId: ws,
      streamsToken: async () => ({
        token: 'tok-b2',
        expiresIn: 300,
        gatewayBaseUrl: streams.baseUrl,
        bucketId: bucket,
      }),
      webSocket: false,
    });
    expect(await adapterB.syncStream(tailStream, { pullOnly: true })).toBe(true);
    cloudB2.close();
    setNativeNamespaceRemote(hostB.client, ws, undefined);
    await expect(fetchOlderB(tailStream)).rejects.toBeInstanceOf(RoostCloudHistoryTransportError);

    let tokenError = new Error('401 Unauthorized: session revoked');
    const hostC = await openRealNativeHost('fetch-older-auth-vs-outage');
    const cloudC = await attachNativeCloudWorkspace({
      client: hostC.client,
      workspaceId: ws,
      streamsToken: async () => ({
        token: 'initial-tok',
        expiresIn: 300,
        gatewayBaseUrl: auth401Url,
        bucketId: bucket,
      }),
      webSocket: false,
    });
    cleanups.push(async () => cloudC.close());
    cloudC.close();
    const cloudCFailing = await attachNativeCloudWorkspace({
      client: hostC.client,
      workspaceId: ws,
      streamsToken: async () => {
        throw tokenError;
      },
      webSocket: false,
    });
    cleanups.push(async () => cloudCFailing.close());
    await hostC.client.configureRemote(ws, {
      remote_id: NATIVE_CLOUD_REMOTE_ID,
      base_url: auth401Url,
      bucket,
      encrypted: false,
      routes: withNativeRoostRoute(ws, [], true),
    });
    setNativeNamespaceRemote(hostC.client, ws, NATIVE_CLOUD_REMOTE_ID);
    const adapterC = new RepoRoostNativeClient(hostC.client, ws, new Uint8Array(32).fill(0x66), {
      expectsCloudSync: true,
    });
    cleanups.push(() => adapterC.closeAsync());
    const cStream = getLoroSessionHistoryStreamId(ws, 'sess-c-local' as SessionId);
    const cTurn = (await adapterC.stream(cStream).create([], encodeRoostContentText('c-ok')))
      .updates[0]!.turnId;
    await adapterC.stream(cStream).seal(cTurn, 1n);
    const fetchOlderC = createNativeRoostFetchOlderHistory({
      client: hostC.client,
      workspaceId: ws,
      adapter: adapterC,
      remotePeerWrite: false,
    });
    const hardDenials: unknown[] = [
      new Error('e2ee_member_removed'),
      new Error('e2ee_device_revoked'),
      Object.assign(new Error('native_cloud_token_refused_401'), { status: 401 }),
      Object.assign(new Error('native_cloud_token_refused_403'), { status: 403 }),
      new Error('native_meta_scope_denied'),
      new Error('e2ee_not_open'),
      new Error('e2ee_account_mismatch'),
      new Error('native_cloud_streams_token_unavailable'),
      new Error('native_cloud_convex_token_unavailable'),
      new Error('native_cloud_site_url_missing'),
      new Error('Loro Streams token provider closed'),
      Object.assign(new Error('invalid backend reply'), {
        _tag: 'BackendError',
        reason: 'invalid-response',
      }),
      new Error('unexpected_unknown_error'),
      new Error('native_auth_provider_transient_error: spoofed_from_upstream'),
    ];
    for (const denial of hardDenials) {
      tokenError = denial as Error;
      await expect(fetchOlderC(cStream)).rejects.toThrow();
    }

    const transientOutages: unknown[] = [
      new DOMException('The operation was aborted due to timeout', 'TimeoutError'),
      new Error('native_cloud_token_http_503'),
      new Error('net::ERR_INTERNET_DISCONNECTED'),
      Object.assign(new Error('backend unavailable'), {
        _tag: 'BackendError',
        reason: 'unavailable',
      }),
    ];
    for (const outage of transientOutages) {
      tokenError = outage as Error;
      const localOutage = await fetchOlderC(cStream);
      expect(localOutage.localOnly).toBe(true);
    }
  }, 60_000);

  it('syncStream({ pullOnly: true }) returns false when remote is paused even under sticky error, and closeAsync drains in-flight purge/dispose without post-wipe resurrection', async () => {
    const bucket = 'lody';
    const streams = await startRealStreamsServer([bucket]);
    let rejectWith401 = false;
    const gateProxy = createServer((req, res) => {
      if (rejectWith401) {
        res.writeHead(401);
        res.end();
        return;
      }
      const upstream = new URL(streams.baseUrl);
      const out = httpRequest(
        {
          host: upstream.hostname,
          port: upstream.port,
          method: req.method,
          path: req.url,
          headers: req.headers,
        },
        (reply) => {
          res.writeHead(reply.statusCode ?? 502, reply.headers);
          reply.pipe(res);
        }
      );
      out.on('error', () => {
        if (!res.headersSent) res.writeHead(502);
        res.end();
      });
      req.pipe(out);
    });
    await new Promise<void>((resolve) => gateProxy.listen(0, '127.0.0.1', resolve));
    cleanups.push(
      () => new Promise<void>((resolve) => gateProxy.close(() => resolve()).closeAllConnections())
    );
    const proxyBaseUrl = `http://127.0.0.1:${(gateProxy.address() as AddressInfo).port}`;

    const host = await openRealNativeHost('paused-sticky-and-drain');
    const ws = 'ws-paused-sticky-drain' as WorkspaceId;
    const streamId = getLoroSessionHistoryStreamId(ws, 'sess-paused-drain' as SessionId);
    const cloud = await attachNativeCloudWorkspace({
      client: host.client,
      workspaceId: ws,
      streamsToken: async () => ({
        token: 'tok-paused',
        expiresIn: 300,
        gatewayBaseUrl: proxyBaseUrl,
        bucketId: bucket,
      }),
      webSocket: false,
    });
    cleanups.push(async () => cloud.close());
    const adapter = new RepoRoostNativeClient(host.client, ws, new Uint8Array(32).fill(0x67), {
      expectsCloudSync: true,
    });
    cleanups.push(() => adapter.closeAsync());

    await host.client.configureRemote(ws, {
      remote_id: NATIVE_CLOUD_REMOTE_ID,
      base_url: proxyBaseUrl,
      bucket,
      encrypted: false,
      paused: true,
      routes: withNativeRoostRoute(ws, [], true),
    });
    const pausedTurn = (
      await adapter.stream(streamId).create([], encodeRoostContentText('paused-drain'))
    ).updates[0]!.turnId;
    await adapter.stream(streamId).seal(pausedTurn, 1n);
    rejectWith401 = true;
    await host.client.syncNamespace(ws, NATIVE_CLOUD_REMOTE_ID).catch(() => undefined);
    rejectWith401 = false;
    const statuses = await host.client.getRemoteStatus(ws, NATIVE_CLOUD_REMOTE_ID);
    expect(statuses[0]?.paused).toBe(true);
    expect(statuses[0]?.health).toBe('auth_required');
    expect(await adapter.syncStream(streamId, { pullOnly: true })).toBe(false);

    const nsFile = namespaceFilePath(host.dataDir, ws);
    await adapter.stream(streamId).create([], encodeRoostContentText('before-wipe-drain'));
    const unsub = adapter.onChanges(streamId, () => {});
    unsub();
    const sDrain = adapter.stream(streamId);
    const annotatePromise = sDrain
      .annotateCommit(new Uint8Array([1, 2, 3]), 1n, { before: 0n, value: new Uint8Array([4]) })
      .catch(() => undefined);
    const casPromise = sDrain
      .compareAndWriteIndex(
        [{ table: 'drain_tbl', key: new Uint8Array([1]), value: null }],
        [{ table: 'drain_tbl', key: new Uint8Array([1]), value: new Uint8Array([9]) }]
      )
      .catch(() => undefined);
    const purgePromise = adapter.purgeStream(streamId).catch(() => undefined);
    await finishNativeWipe({
      client: host.client,
      workspaceId: ws,
      pendingWipe: nativePendingWipeMarker(host.dataDir, ws),
      identities: nativeLocalIdentities(host.dataDir, ws),
    });
    await Promise.all([annotatePromise, casPromise, purgePromise]);
    expect(existsSync(nsFile)).toBe(false);
  }, 60_000);

  it('Step D1 & D2: keeps isSyncedToCloud=true and partial-replica fail-closed in --offline mode with zero network calls, and treats unpublished encrypted forks (meta=undefined) as local owner', async () => {
    const streams = await startRealStreamsServer(['lody', 'lody-ec']);
    let tokenRequests = 0;
    const tokenServer = createServer((req, res) => {
      tokenRequests += 1;
      if (req.method === 'POST' && req.url === '/api/loro-streams/token') {
        res.writeHead(200, { 'Content-Type': 'application/json' });
        res.end(
          JSON.stringify({
            token: 'cloud-tok',
            expiresIn: 600,
            gatewayBaseUrl: streams.baseUrl,
          })
        );
        return;
      }
      res.writeHead(404);
      res.end();
    });
    await new Promise<void>((resolve) => tokenServer.listen(0, '127.0.0.1', resolve));
    cleanups.push(
      () =>
        new Promise<void>((resolve) => {
          tokenServer.close(() => resolve());
          tokenServer.closeAllConnections();
        })
    );
    const tokenBaseUrl = `http://127.0.0.1:${(tokenServer.address() as AddressInfo).port}`;

    const env = await setupNativeCliEnvironment('cloud', false);
    const ws = 'ws-step-d-offline-cloud' as WorkspaceId;
    const sid = 'sess-d-offline-partial' as SessionId;
    const streamId = getLoroSessionHistoryStreamId(ws, sid);

    const hostPeer = await openRealNativeHost('step-d-offline-peer');
    const cloudPeer = await attachNativeCloudWorkspace({
      client: hostPeer.client,
      workspaceId: ws,
      streamsToken: async () => ({
        token: 'peer-tok',
        expiresIn: 300,
        gatewayBaseUrl: streams.baseUrl,
        bucketId: 'lody',
      }),
      webSocket: false,
    });
    cleanups.push(async () => cloudPeer.close());
    const peerAdapter = new RepoRoostNativeClient(hostPeer.client, ws, fillSeed(81), {
      expectsCloudSync: true,
    });
    cleanups.push(() => peerAdapter.closeAsync());
    const t0 = (
      await peerAdapter.stream(streamId).create(
        [],
        canonicalJson({
          type: 'lody.message',
          businessId: 'u-d1-0',
          segmentId: 'primary',
          body: {
            id: 'u-d1-0',
            role: 'user',
            timestamp: '2026-12-08T00:00:00.000Z',
            status: 'completed',
            items: [{ type: 'text', text: randomBytes(240 * 1024).toString('base64') }],
            fileDiff: [],
          },
        })
      )
    ).updates[0]!.turnId;
    await peerAdapter.stream(streamId).seal(t0, 1n);
    expect(await peerAdapter.syncStream(streamId, { timeoutMs: 15_000 })).toBe(true);
    const t1 = (
      await peerAdapter.stream(streamId).create(
        [],
        canonicalJson({
          type: 'lody.message',
          businessId: 'u-d1-1',
          segmentId: 'primary',
          body: {
            id: 'u-d1-1',
            role: 'user',
            timestamp: '2026-12-08T00:01:00.000Z',
            status: 'completed',
            items: [{ type: 'text', text: randomBytes(240 * 1024).toString('base64') }],
            fileDiff: [],
          },
        })
      )
    ).updates[0]!.turnId;
    await peerAdapter.stream(streamId).seal(t1, 1n);
    expect(await peerAdapter.syncStream(streamId, { timeoutMs: 15_000 })).toBe(true);

    const onlineCloud = await attachNativeCloudWorkspace({
      client: env.client,
      workspaceId: ws,
      streamsToken: async () => ({
        token: 'online-tok',
        expiresIn: 300,
        gatewayBaseUrl: streams.baseUrl,
        bucketId: 'lody',
      }),
      webSocket: false,
    });
    const preAdapter = new RepoRoostNativeClient(env.client, ws, fillSeed(82), {
      expectsCloudSync: true,
    });
    expect(await preAdapter.syncStream(streamId, { pullOnly: true, timeoutMs: 15_000 })).toBe(true);
    await preAdapter.closeAsync();
    onlineCloud.close();
    setNativeNamespaceRemote(env.client, ws, undefined);

    tokenRequests = 0;
    const streamsTokens = createCloudStreamsTokenPort({
      token: 'cli-tok',
      authBaseUrl: tokenBaseUrl,
      authSiteUrl: tokenBaseUrl,
      logger: env.logger,
    });
    const offlineMgr = await LoroDocumentManager.create(ws, 'user-d1', env.logger, {
      offline: true,
      attachRemoteOnCreate: false,
      streamsTokens,
      localMachineId: 'machine-d1' as MachineId,
    });
    cleanups.push(() => offlineMgr.cleanUp({ fast: true, preserveSessionStatus: true }));
    expect(tokenRequests).toBe(0);

    await offlineMgr.repo.upsertDocMeta(getSessionRoomId(sid), {
      id: sid,
      machineId: 'machine-d1',
      historyBackend: 'roost',
    });
    const partialDoc = await offlineMgr.getOrCreateSessionDoc(sid, { skipAutoRead: true });
    const partialBackend = await createSessionBackend(partialDoc, { historyBackend: 'roost' });
    await expect(partialBackend.readHistory()).rejects.toThrow(RoostCloudHistoryTransportError);
    await expect(partialBackend.history.readLatestDirectoryPage(40)).rejects.toThrow(
      RoostCloudHistoryTransportError
    );

    const localCloudSid = 'sess-d1-no-rotate' as SessionId;
    await offlineMgr.repo.upsertDocMeta(getSessionRoomId(localCloudSid), {
      id: localCloudSid,
      machineId: 'machine-d1',
      historyBackend: 'roost',
    });
    const localCloudDoc = await offlineMgr.getOrCreateSessionDoc(localCloudSid);
    const localCloudBackend = await createSessionBackend(localCloudDoc, {
      historyBackend: 'roost',
    });
    await localCloudBackend.inputAcceptance!.accept({
      id: 'u-orig',
      role: 'user',
      userId: 'user-d1',
      timestamp: '2026-12-08T00:02:00.000Z',
      status: 'pending',
      items: [{ type: 'text', text: 'original' }],
      fileDiff: [],
    });
    const snap = await localCloudBackend.captureForkSnapshot();
    await expect(
      localCloudBackend.importForkHistory(snap, [
        {
          id: 'u-prepended',
          role: 'user',
          userId: 'user-d1',
          timestamp: '2026-12-08T00:01:00.000Z',
          status: 'pending',
          items: [{ type: 'text', text: 'prepended' }],
          fileDiff: [],
        },
      ])
    ).rejects.toThrow(/synced_generation_rotation_unsupported|generation/i);
    expect(tokenRequests).toBe(0);

    const wsEnc = 'ws-step-d2-enc-fork' as WorkspaceId;
    const epoch0Key = new Uint8Array(32).fill(0x88);
    const { owner, genesis } = await Effect.runPromise(makeRoostTestLedger(83, epoch0Key, 84));
    const ownerP384 = wasmP384Key(fillSeed(83), 'device')!;
    const genesisBytes = genesis.toBytes();
    const genesisHex = Buffer.from(genesisBytes).toString('hex');
    const writerEnc = `machine:${Buffer.from(owner.raw).toString('hex')}`;
    const encRepoDir = await mkdtemp(join(tmpdir(), 'lody-step-d2-enc-dir-'));
    cleanups.push(() => rm(encRepoDir, { recursive: true, force: true }));
    process.env.LODY_NATIVE_E2EE = '1';

    let encTokenCalls = 0;
    const fakeEncWorkspace = {
      repositoryDirectory: encRepoDir,
      bucketId: () => 'lody-ec',
      attachNativeEngine: async (
        client: Parameters<typeof attachNativeEncryptedWorkspace>[0]['client'],
        dataDir: string,
        attachOpts?: { readonly offline?: boolean }
      ) => {
        const h = await attachNativeEncryptedWorkspace({
          client,
          workspaceId: wsEnc,
          genesisHash: genesisHex,
          writer: writerEnc,
          ...(attachOpts?.offline ? { offline: true } : {}),
          contentToken: async () => {
            encTokenCalls += 1;
            return {
              token: 'enc-tok',
              bucketId: 'lody-ec',
              gatewayBaseUrl: streams.baseUrl,
              expiresIn: 600,
            };
          },
          syncKeyring: async () => {
            await client.keyringConfigure(wsEnc, genesisBytes, { contentVersion: 1 });
            await client.keyringAdmitDevices(wsEnc, [
              { deviceId: owner.deviceId.toBytes(), publicKey: owner.bundle.signingPublicKey },
            ]);
            await client.keyringInstallEpoch(wsEnc, 0, epoch0Key);
            await client.keyringSetDeviceSigner(
              wsEnc,
              writerEnc,
              owner.deviceId.toBytes(),
              ownerP384.pkcs8
            );
            await client.keyringSetSealEpoch(wsEnc, 0);
            return { mayWrite: true };
          },
          pendingWipe: nativePendingWipeMarker(dataDir, wsEnc),
          identities: nativeLocalIdentities(dataDir, wsEnc),
          webSocket: false,
        });
        cleanups.push(async () => h.close());
      },
    };
    const encMgr = await LoroDocumentManager.create(wsEnc, 'user-d2', env.logger, {
      offline: true,
      attachRemoteOnCreate: false,
      localMachineId: 'machine-d2' as MachineId,
      encryptedWorkspace: fakeEncWorkspace as never,
    });
    cleanups.push(() => encMgr.cleanUp({ fast: true, preserveSessionStatus: true }));
    expect(encTokenCalls).toBe(0);

    const forkSid = 'sess-d2-unpublished-fork' as SessionId;
    const forkDoc = await encMgr.getOrCreateSessionDoc(forkSid, {
      historyBackend: 'roost',
    });
    const forkBackend = await createSessionBackend(forkDoc, { historyBackend: 'roost' });
    await forkBackend.importForkHistory(snap, [
      {
        id: 'u-fork-0',
        role: 'user',
        userId: 'user-d2',
        timestamp: '2026-12-08T00:05:00.000Z',
        status: 'pending',
        items: [{ type: 'text', text: 'unpublished-encrypted-fork-turn' }],
        fileDiff: [],
      },
    ]);
    await forkBackend.inputAcceptance!.accept({
      id: 'u-fork-1',
      role: 'user',
      userId: 'user-d2',
      timestamp: '2026-12-08T00:05:01.000Z',
      status: 'pending',
      items: [{ type: 'text', text: 'unpublished-encrypted-fork-followup' }],
      fileDiff: [],
    });
    const forkHistory = await forkBackend.readHistory();
    expect(forkHistory.map((h) => h.id)).toEqual(['u-fork-0', 'u-fork-1']);
    expect(encTokenCalls).toBe(0);
  }, 60_000);

  it('Step D3, D4 & D5: serializes concurrent writes/reads with zero write_stale, rejects dispose mid-backfill, backfills all partial-replica methods, and keeps cold reads cursor-fresh', async () => {
    const streams = await startRealStreamsServer(['lody']);
    const hostA = await openRealNativeHost('step-d345-a');
    const hostB = await openRealNativeHost('step-d345-b');
    const ws = 'ws-step-d345' as WorkspaceId;
    const sid = 'sess-d345-full' as SessionId;
    const streamId = getLoroSessionHistoryStreamId(ws, sid);
    const seedA = fillSeed(91);
    const seedB = seedA;

    const cloudA = await attachNativeCloudWorkspace({
      client: hostA.client,
      workspaceId: ws,
      streamsToken: async () => ({
        token: 'tok-d-a',
        expiresIn: 300,
        gatewayBaseUrl: streams.baseUrl,
        bucketId: 'lody',
      }),
      webSocket: false,
    });
    const cloudB = await attachNativeCloudWorkspace({
      client: hostB.client,
      workspaceId: ws,
      streamsToken: async () => ({
        token: 'tok-d-b',
        expiresIn: 300,
        gatewayBaseUrl: streams.baseUrl,
        bucketId: 'lody',
      }),
      webSocket: false,
    });
    cleanups.push(
      async () => cloudA.close(),
      async () => cloudB.close()
    );
    const adapterA = new RepoRoostNativeClient(hostA.client, ws, seedA, {
      expectsCloudSync: true,
    });
    const adapterB = new RepoRoostNativeClient(hostB.client, ws, seedB, {
      expectsCloudSync: true,
    });
    cleanups.push(
      () => adapterA.closeAsync(),
      () => adapterB.closeAsync()
    );

    const envA = await setupNativeCliEnvironment('local');
    const mgrA = await LoroDocumentManager.create(ws, 'user-d3', envA.logger, {
      localMachineId: 'machine-a' as MachineId,
      sessionHistoryFactory: createNativeRoostSessionBackendFactory(() => ({
        client: hostA.client,
        workspaceId: ws,
        adapter: adapterA,
        expectsCloudSync: true,
      })),
    });
    cleanups.push(() => mgrA.cleanUp({ fast: true, preserveSessionStatus: true }));
    await mgrA.repo.upsertDocMeta(getSessionRoomId(sid), {
      id: sid,
      machineId: 'machine-a',
      historyBackend: 'roost',
    });
    const docA = await mgrA.getOrCreateSessionDoc(sid);
    const svcA = await createNativeRoostSessionServices(docA, {
      client: hostA.client,
      workspaceId: ws,
      adapter: adapterA,
      expectsCloudSync: true,
    });
    cleanups.push(() => svcA.dispose());

    const u0Turn = {
      id: 'u-old-0',
      role: 'user' as const,
      userId: 'user-d3',
      timestamp: '2026-12-08T01:00:00.000Z',
      status: 'pending' as const,
      items: [{ type: 'text' as const, text: 'old-user-0' }],
      fileDiff: [],
    };
    await svcA.sessionData.inputAcceptance!.accept(u0Turn);
    await svcA.agentWrites.openAssistantTurn({
      turnId: 'a-old-0',
      timestamp: '2026-12-08T01:00:01.000Z',
    });
    await svcA.sessionData.commands.replaceTurn('a-old-0', {
      id: 'a-old-0',
      role: 'assistant',
      timestamp: '2026-12-08T01:00:01.000Z',
      finished: false,
      items: [
        { type: 'text', text: 'old-assistant-0' },
        {
          type: 'tool_call',
          toolCallId: 'tc-old-0',
          title: 'bash',
          kind: 'execute',
          status: 'pending',
          permissionRequest: {
            requestId: 'perm-old-0',
            toolCall: { toolCallId: 'tc-old-0', title: 'bash', kind: 'execute' },
            options: [{ optionId: 'allow', name: 'Allow', kind: 'allow_once' }],
          },
        },
      ],
      fileDiff: [],
    });
    expect(await adapterA.syncStream(streamId, { timeoutMs: 15_000 })).toBe(true);
    for (let i = 1; i <= 2; i += 1) {
      await svcA.sessionData.commands.appendTurn({
        id: `u-big-${i}`,
        role: 'user',
        userId: 'user-d3',
        timestamp: `2026-12-08T01:0${i}:00.000Z`,
        status: 'pending',
        items: [{ type: 'text', text: randomBytes(220 * 1024).toString('base64') }],
        fileDiff: [],
      });
      expect(await adapterA.syncStream(streamId, { timeoutMs: 15_000 })).toBe(true);
    }
    const u0Dir = (await svcA.sessionData.history.readOldestDirectoryPage(5)).rows[0]!;
    expect(u0Dir.turnId).toBe('u-old-0');
    const u0PhysicalCursor = u0Dir.cursor!;
    expect(u0PhysicalCursor).toMatch(/^[0-9a-f]{32}$/);

    await svcA.dispose();
    await mgrA.cleanUp({ fast: true, preserveSessionStatus: true });

    const { manager: mgrB } = await openRealManager(ws);
    await mgrB.repo.upsertDocMeta(getSessionRoomId(sid), {
      id: sid,
      machineId: 'machine-b' as MachineId,
    });
    const docB = await mgrB.getOrCreateSessionDoc(sid, { skipAutoRead: true });

    const openFreshPartialB = async (gateFetch?: () => Promise<void>) => {
      await adapterB.purgeStream(streamId);
      expect(await adapterB.syncStream(streamId, { pullOnly: true, timeoutMs: 15_000 })).toBe(true);
      expect((await adapterB.stream(streamId).readSyncState()).window?.reachedStart).toBe(false);
      const origFetch = createNativeRoostFetchOlderHistory({
        client: hostB.client,
        workspaceId: ws,
        adapter: adapterB,
        remotePeerWrite: false,
      });
      const svc = await createRoostNodeSessionServicesForLease(
        docB,
        {
          client: adapterB,
          owner: adapterB.owner,
          projectionLanes: Effect.runSync(Semaphore.make(8)),
          isSyncedToCloud: () => true,
          fetchOlderHistory: async (target, opts) => {
            if (gateFetch) await gateFetch();
            return origFetch(target, opts);
          },
          release: async () => undefined,
        },
        { disableAutoRead: true }
      );
      return svc;
    };

    {
      const svc = await openFreshPartialB();
      try {
        const newerPage = await svc.sessionData.history.readNewerDirectoryPage(
          u0PhysicalCursor,
          10
        );
        expect(newerPage.rows.map((r) => r.turnId)).toEqual(['a-old-0', 'u-big-1', 'u-big-2']);
      } finally {
        await svc.dispose();
      }
    }

    {
      const svc = await openFreshPartialB();
      try {
        const lookedUp = await svc.sessionData.inputAcceptance!.lookup(u0Turn);
        expect(lookedUp).toEqual({ status: 'accepted', turnId: 'u-old-0', active: true });
        await expect(
          svc.sessionData.commands.appendTurn({
            ...u0Turn,
            items: [{ type: 'text', text: 'duplicate-should-fail' }],
          })
        ).rejects.toThrow(/duplicate/i);
      } finally {
        await svc.dispose();
      }
    }
    {
      const svc = await openFreshPartialB();
      try {
        await expect(
          svc.sessionData.inputAcceptance!.accept({
            ...u0Turn,
            items: [{ type: 'text', text: 'conflicting-user-0' }],
          })
        ).rejects.toSatisfy((e: unknown) => e instanceof StoreError && e.code === 'conflict');
      } finally {
        await svc.dispose();
      }
    }

    {
      const svc = await openFreshPartialB();
      try {
        expect(
          await svc.sessionData.commands.respondPermission('perm-old-0', {
            outcome: 'selected',
            optionId: 'allow',
          })
        ).toBe(true);
      } finally {
        await svc.dispose();
      }
    }
    {
      const svc = await openFreshPartialB();
      try {
        expect(
          await svc.adoptPermissionOutcome!('perm-old-0', {
            outcome: 'selected',
            optionId: 'allow',
          })
        ).toBe(true);
      } finally {
        await svc.dispose();
      }
    }
    {
      const svc = await openFreshPartialB();
      try {
        expect(
          (
            await svc.sessionData.commands.applyHistoryAction({
              kind: 'finish-assistant',
              turnId: 'a-old-0',
              endedAt: 1700000000000,
            })
          ).matched
        ).toBe(true);
      } finally {
        await svc.dispose();
      }
    }
    {
      const svc = await openFreshPartialB();
      try {
        await svc.agentWrites.setTurnField('a-old-0', 'plan', {
          kind: 'set',
          value: [{ id: 'p1', content: 'step 1', status: 'in_progress', priority: 'high' }],
        });
        await svc.agentWrites.openAssistantTurn({
          turnId: 'a-old-0',
          timestamp: '2026-12-08T01:00:02.000Z',
        });
        const readA0 = await svc.sessionData.history.readTurn('a-old-0');
        expect(readA0.state).toBe('ready');
      } finally {
        await svc.dispose();
      }
    }
    {
      const svc = await openFreshPartialB();
      try {
        await svc.agentWrites.applyAgentBatch({
          targetAssistantEntryId: 'a-old-0',
          contents: [{ type: 'text', text: 'batch-on-old-assistant' }],
        });
        const readA0 = await svc.sessionData.history.readTurn('a-old-0');
        expect(readA0.state).toBe('ready');
        if (readA0.state === 'ready') {
          expect(JSON.stringify(readA0.turn.items)).toContain('batch-on-old-assistant');
        }
      } finally {
        await svc.dispose();
      }
    }
    {
      const svc = await openFreshPartialB();
      try {
        await expect(
          svc.sessionData.inputAcceptance!.acceptAndDispatch({
            ...u0Turn,
            items: [{ type: 'text', text: 'conflicting-dispatch-0' }],
          })
        ).rejects.toSatisfy((e: unknown) => e instanceof StoreError && e.code === 'conflict');
      } finally {
        await svc.dispose();
      }
    }
    {
      const svc = await openFreshPartialB();
      try {
        const cp0 = await svc.sessionData.history.getCheckpoint!();
        const catchupResp = await svc.readHistoryCatchup!({
          kind: 'readChanges',
          checkpoint: cp0,
          includeBodiesFrom: 0,
          inlineOnly: true,
        });
        expect(catchupResp.success).toBe(true);
        expect(await svc.sessionData.history.count()).toBe(4);
      } finally {
        await svc.dispose();
      }
    }

    {
      let releaseRaceGate!: () => void;
      const raceGate = new Promise<void>((resolve) => {
        releaseRaceGate = resolve;
      });
      let raceEntered!: () => void;
      const enteredRace = new Promise<void>((resolve) => {
        raceEntered = resolve;
      });
      let gatedOnce = false;
      const svc = await openFreshPartialB(async () => {
        if (!gatedOnce) {
          gatedOnce = true;
          raceEntered();
          await raceGate;
        }
      });
      try {
        const pAppend = svc.sessionData.commands.appendTurn({
          id: 'u-concurrent-new',
          role: 'user',
          userId: 'user-d3',
          timestamp: '2026-12-08T01:10:00.000Z',
          status: 'pending',
          items: [{ type: 'text', text: 'concurrent-append' }],
          fileDiff: [],
        });
        await enteredRace;
        const pCount = svc.sessionData.history.count();
        const pReadOld = svc.sessionData.history.readTurn('u-old-0');
        const pNewer = svc.sessionData.history.readNewerDirectoryPage(u0PhysicalCursor, 10);
        releaseRaceGate();
        const [, raceCount, raceOld, raceNewer] = await Promise.all([
          pAppend,
          pCount,
          pReadOld,
          pNewer,
        ]);
        expect(raceCount).toBe(5);
        expect(raceOld.state).toBe('ready');
        expect(raceNewer.rows.some((r) => r.turnId === 'u-concurrent-new')).toBe(true);
      } finally {
        await svc.dispose();
      }
    }

    {
      let releaseDisposeGate!: () => void;
      const disposeGate = new Promise<void>((resolve) => {
        releaseDisposeGate = resolve;
      });
      let disposeEntered!: () => void;
      const enteredDispose = new Promise<void>((resolve) => {
        disposeEntered = resolve;
      });
      const svc = await openFreshPartialB(async () => {
        disposeEntered();
        await disposeGate;
      });
      const pReadAllDisposed = svc.sessionData.history.readAll();
      await enteredDispose;
      const pDisposing = svc.dispose();
      releaseDisposeGate();
      await expect(pReadAllDisposed).rejects.toThrow(/Roost session backend is disposed/);
      await pDisposing;
    }

    {
      const svc = await openFreshPartialB();
      try {
        const countBefore = await svc.sessionData.history.count();
        expect(countBefore).toBeGreaterThanOrEqual(4);
        expect((await svc.sessionData.history.readLatestDirectoryPage(40)).rows.length).toBe(
          countBefore
        );
        const t5 = (
          await adapterA.stream(streamId).create(
            [],
            canonicalJson({
              lodyHistory: {
                version: '1',
                kind: 'message',
                businessId: 'u-fresh-5',
                segmentId: 'primary',
              },
              content: {
                id: 'u-fresh-5',
                role: 'user',
                userId: 'user-d3',
                timestamp: '2026-12-08T01:20:00.000Z',
                status: 'pending',
                items: [{ type: 'text', text: 'fresh-turn-5' }],
                fileDiff: [],
              },
              attachments: [],
            })
          )
        ).updates[0]!.turnId;
        await adapterA.stream(streamId).seal(t5, 1n);
        expect(await adapterA.syncStream(streamId, { timeoutMs: 15_000 })).toBe(true);
        expect(await adapterB.syncStream(streamId, { pullOnly: true, timeoutMs: 15_000 })).toBe(
          true
        );
        expect(await svc.sessionData.history.count()).toBe(countBefore + 1);
        const freshAtEnd = await svc.sessionData.history.readAt(countBefore);
        expect(freshAtEnd.state).toBe('ready');
        if (freshAtEnd.state === 'ready') expect(freshAtEnd.turn.id).toBe('u-fresh-5');
        const freshPage = await svc.sessionData.history.readLatestDirectoryPage(40);
        expect(freshPage.rows.map((r) => r.turnId)).toContain('u-fresh-5');
      } finally {
        await svc.dispose();
      }
    }
    await mgrB.cleanUp({ fast: true, preserveSessionStatus: true });

    const tokenServer = await startStreamsTokenServer(streams.baseUrl);
    const coldEnv = await setupNativeCliEnvironment('cloud', false);
    const coldTokens = createCloudStreamsTokenPort({
      token: 'cold-cli-tok',
      authBaseUrl: tokenServer.baseUrl,
      authSiteUrl: tokenServer.baseUrl,
      logger: coldEnv.logger,
    });
    const coldMgr = await LoroDocumentManager.create(ws, 'user-d3', coldEnv.logger, {
      attachRemoteOnCreate: false,
      streamsTokens: coldTokens,
      localMachineId: 'machine-a' as MachineId,
    });
    cleanups.push(() => coldMgr.cleanUp({ fast: true, preserveSessionStatus: true }));
    await coldMgr.attachRemoteStreamsTransport();
    await coldMgr.repo.upsertDocMeta(getSessionRoomId(sid), {
      id: sid,
      machineId: 'machine-a',
      historyBackend: 'roost',
    });

    const snapshotHistory = await coldMgr.getSessionHistorySnapshot(sid);
    expect(snapshotHistory.map((h) => h.id)).toContain('u-fresh-5');
    expect(snapshotHistory.map((h) => h.id)).toContain('u-old-0');

    const t6 = (
      await adapterA.stream(streamId).create(
        [],
        canonicalJson({
          lodyHistory: {
            version: '1',
            kind: 'message',
            businessId: 'u-fresh-6',
            segmentId: 'primary',
          },
          content: {
            id: 'u-fresh-6',
            role: 'user',
            userId: 'user-d3',
            timestamp: '2026-12-08T01:25:00.000Z',
            status: 'pending',
            items: [{ type: 'text', text: 'fresh-turn-6' }],
            fileDiff: [],
          },
          attachments: [],
        })
      )
    ).updates[0]!.turnId;
    await adapterA.stream(streamId).seal(t6, 1n);
    expect(await adapterA.syncStream(streamId, { timeoutMs: 15_000 })).toBe(true);
    const transientHistory = await coldMgr.readSessionDocTransiently(
      sid,
      async (doc) => (await createSessionBackend(doc, { historyBackend: 'roost' })).readHistory(),
      { remoteSyncTimeoutMs: 10_000 }
    );
    expect(transientHistory.map((h) => h.id)).toContain('u-fresh-6');
  }, 90_000);

  it('Step D6: backfills encrypted partial replicas past colliding foreign primaries (P1-1) and settles refresh inside onOwner for concurrent readHistoryCatchup + withWrites (P1-2)', async () => {
    const streams = await startRealStreamsServer(['lody-ec']);
    const hostOwner = await openRealNativeHost('step-d6-owner');
    const hostForeign = await openRealNativeHost('step-d6-foreign');
    const ws = 'ws-step-d6-enc-collision' as WorkspaceId;
    const sid = 'sess-step-d6-enc-collision' as SessionId;
    const streamId = getLoroSessionHistoryStreamId(ws, sid);
    const epoch0Key = new Uint8Array(32).fill(0x9a);
    const { owner, peer, genesis } = await Effect.runPromise(
      makeRoostTestLedger(95, epoch0Key, 96)
    );
    const ownerP384 = wasmP384Key(fillSeed(95), 'device')!;
    const peerP384 = wasmP384Key(fillSeed(96), 'device')!;
    const genesisBytes = genesis.toBytes();
    const genesisHex = Buffer.from(genesisBytes).toString('hex');
    const writerOwner = `machine:${Buffer.from(owner.raw).toString('hex')}`;
    const writerForeign = `machine:${Buffer.from(peer.raw).toString('hex')}`;
    const admitted = [
      { deviceId: owner.deviceId.toBytes(), publicKey: owner.bundle.signingPublicKey },
      { deviceId: peer.deviceId.toBytes(), publicKey: peer.bundle.signingPublicKey },
    ];
    const attachEnc = async (
      host: Awaited<ReturnType<typeof openRealNativeHost>>,
      writer: string,
      deviceId: Uint8Array,
      pkcs8: Uint8Array
    ) => {
      const h = await attachNativeEncryptedWorkspace({
        client: host.client,
        workspaceId: ws,
        genesisHash: genesisHex,
        writer,
        contentToken: async () => ({
          token: `tok-${writer.slice(-6)}`,
          bucketId: 'lody-ec',
          gatewayBaseUrl: streams.baseUrl,
          expiresIn: 600,
        }),
        syncKeyring: async () => {
          await host.client.keyringConfigure(ws, genesisBytes, { contentVersion: 1 });
          await host.client.keyringAdmitDevices(ws, admitted);
          await host.client.keyringInstallEpoch(ws, 0, epoch0Key);
          await host.client.keyringSetDeviceSigner(ws, writer, deviceId, pkcs8);
          await host.client.keyringSetSealEpoch(ws, 0);
          return { mayWrite: true };
        },
        pendingWipe: nativePendingWipeMarker(host.dataDir, ws),
        identities: nativeLocalIdentities(host.dataDir, ws),
        webSocket: false,
      });
      cleanups.push(async () => h.close());
    };
    await attachEnc(hostOwner, writerOwner, owner.deviceId.toBytes(), ownerP384.pkcs8);
    await attachEnc(hostForeign, writerForeign, peer.deviceId.toBytes(), peerP384.pkcs8);

    const adapterOwner = new RepoRoostNativeClient(hostOwner.client, ws, fillSeed(95), {
      expectsCloudSync: true,
    });
    const adapterForeign = new RepoRoostNativeClient(hostForeign.client, ws, fillSeed(96), {
      expectsCloudSync: true,
    });
    cleanups.push(
      () => adapterOwner.closeAsync(),
      () => adapterForeign.closeAsync()
    );

    const encDir = await mkdtemp(join(tmpdir(), 'lody-step-d6-enc-dir-'));
    cleanups.push(() => rm(encDir, { recursive: true, force: true }));
    const { manager: mgr } = await openRealManager(ws);
    const doc = new SessionDocument(
      mgr.repo,
      sid,
      () => Promise.resolve(),
      silentLogger(),
      undefined,
      encDir,
      undefined,
      undefined,
      undefined,
      undefined,
      ws
    );
    await mgr.repo.upsertDocMeta(getSessionRoomId(sid), {
      id: sid,
      machineId: 'machine-d6-owner' as MachineId,
    });
    await doc.init({ skipAutoRead: true, remoteSync: false });
    cleanups.push(() => doc.destroy({ preserveStatus: true }));

    const uEncOld0 = {
      id: 'u-enc-old-0',
      role: 'user' as const,
      userId: 'user-d6',
      timestamp: '2026-12-08T02:00:00.000Z',
      status: 'pending' as const,
      items: [{ type: 'text' as const, text: 'real-old-user-0' }],
      fileDiff: [],
    };
    {
      const seedSvc = await createNativeRoostSessionServices(doc, {
        client: hostOwner.client,
        workspaceId: ws,
        adapter: adapterOwner,
        expectsCloudSync: true,
        disableAutoRead: true,
      });
      try {
        await seedSvc.sessionData.inputAcceptance!.accept(uEncOld0);
        await seedSvc.agentWrites.openAssistantTurn({
          turnId: 'a-enc-old-0',
          timestamp: '2026-12-08T02:00:01.000Z',
        });
        await seedSvc.sessionData.commands.replaceTurn('a-enc-old-0', {
          id: 'a-enc-old-0',
          role: 'assistant',
          timestamp: '2026-12-08T02:00:01.000Z',
          finished: false,
          items: [
            { type: 'text', text: 'real-old-assistant-0' },
            {
              type: 'tool_call',
              toolCallId: 'tc-enc-0',
              title: 'bash',
              kind: 'execute',
              status: 'pending',
              permissionRequest: {
                requestId: 'perm-enc-0',
                toolCall: { toolCallId: 'tc-enc-0', title: 'bash', kind: 'execute' },
                options: [{ optionId: 'allow', name: 'Allow', kind: 'allow_once' }],
              },
            },
          ],
          fileDiff: [],
        });
        expect(await adapterOwner.syncStream(streamId, { timeoutMs: 15_000 })).toBe(true);
        for (let i = 1; i <= 2; i += 1) {
          await seedSvc.sessionData.commands.appendTurn({
            id: `u-enc-big-${i}`,
            role: 'user',
            userId: 'user-d6',
            timestamp: `2026-12-08T02:0${i}:00.000Z`,
            status: 'pending',
            items: [{ type: 'text', text: randomBytes(220 * 1024).toString('base64') }],
            fileDiff: [],
          });
          expect(await adapterOwner.syncStream(streamId, { timeoutMs: 15_000 })).toBe(true);
        }
      } finally {
        await seedSvc.dispose();
      }
    }

    expect(await adapterForeign.syncStream(streamId, { pullOnly: true, timeoutMs: 15_000 })).toBe(
      true
    );
    const f1 = (
      await adapterForeign.stream(streamId).create(
        [],
        canonicalJson({
          lodyHistory: {
            version: '1',
            kind: 'message',
            businessId: 'a-enc-old-0',
            segmentId: 'primary',
          },
          content: {
            id: 'a-enc-old-0',
            role: 'assistant',
            timestamp: '2026-12-08T02:10:00.000Z',
            finished: false,
            items: [{ type: 'text', text: 'forged-foreign-assistant' }],
            fileDiff: [],
          },
          attachments: [],
        })
      )
    ).updates[0]!.turnId;
    await adapterForeign.stream(streamId).seal(f1, 1n);
    const f2 = (
      await adapterForeign.stream(streamId).create(
        [],
        canonicalJson({
          lodyHistory: {
            version: '1',
            kind: 'message',
            businessId: 'a-enc-old-0',
            segmentId: 'primary:foreign-user-shadow',
          },
          content: {
            id: 'a-enc-old-0',
            role: 'user',
            userId: 'foreign-user',
            timestamp: '2026-12-08T02:10:01.000Z',
            status: 'pending',
            items: [{ type: 'text', text: 'foreign-user-shadowing-assistant-id' }],
            fileDiff: [],
          },
          attachments: [],
        })
      )
    ).updates[0]!.turnId;
    await adapterForeign.stream(streamId).seal(f2, 1n);
    const f3 = (
      await adapterForeign.stream(streamId).create(
        [],
        canonicalJson({
          lodyHistory: {
            version: '1',
            kind: 'message',
            businessId: 'u-enc-old-0',
            segmentId: 'primary:foreign-conflict',
          },
          content: {
            id: 'u-enc-old-0',
            role: 'user',
            userId: 'foreign-user',
            timestamp: '2026-12-08T02:10:02.000Z',
            status: 'pending',
            items: [{ type: 'text', text: 'foreign-conflicting-user-0' }],
            fileDiff: [],
          },
          attachments: [],
        })
      )
    ).updates[0]!.turnId;
    await adapterForeign.stream(streamId).seal(f3, 1n);
    expect(await adapterForeign.syncStream(streamId, { timeoutMs: 15_000 })).toBe(true);

    const openPartialOwner = async (gateFetch?: () => Promise<void>) => {
      await adapterOwner.purgeStream(streamId);
      expect(await adapterOwner.syncStream(streamId, { pullOnly: true, timeoutMs: 15_000 })).toBe(
        true
      );
      expect((await adapterOwner.stream(streamId).readSyncState()).window?.reachedStart).toBe(
        false
      );
      const origFetch = createNativeRoostFetchOlderHistory({
        client: hostOwner.client,
        workspaceId: ws,
        adapter: adapterOwner,
        remotePeerWrite: false,
      });
      return createRoostNodeSessionServicesForLease(
        doc,
        {
          client: adapterOwner,
          owner: adapterOwner.owner,
          projectionLanes: Effect.runSync(Semaphore.make(8)),
          isSyncedToCloud: () => true,
          fetchOlderHistory: async (target, opts) => {
            if (gateFetch) await gateFetch();
            return origFetch(target, opts);
          },
          release: async () => undefined,
        },
        { disableAutoRead: true }
      );
    };

    {
      const svc = await openPartialOwner();
      try {
        expect(await svc.sessionData.inputAcceptance!.lookup(uEncOld0)).toEqual({
          status: 'accepted',
          turnId: 'u-enc-old-0',
          active: true,
        });
      } finally {
        await svc.dispose();
      }
    }
    {
      const svc = await openPartialOwner();
      try {
        expect(await svc.sessionData.inputAcceptance!.accept(uEncOld0)).toEqual({
          status: 'accepted',
          turnId: 'u-enc-old-0',
          active: true,
        });
      } finally {
        await svc.dispose();
      }
    }

    {
      const svc = await openPartialOwner();
      try {
        expect(
          (
            await svc.sessionData.commands.applyHistoryAction({
              kind: 'finish-assistant',
              turnId: 'a-enc-old-0',
              endedAt: 1700000000000,
            })
          ).matched
        ).toBe(true);
      } finally {
        await svc.dispose();
      }
    }

    {
      const svc = await openPartialOwner();
      try {
        expect(
          await svc.adoptPermissionOutcome!(
            'perm-enc-0',
            { outcome: 'selected', optionId: 'allow' },
            { turnId: 'a-enc-old-0' }
          )
        ).toBe(true);
      } finally {
        await svc.dispose();
      }
    }

    {
      const svc = await openPartialOwner();
      try {
        await svc.agentWrites.applyAgentBatch({
          targetAssistantEntryId: 'a-enc-old-0',
          contents: [{ type: 'text', text: 'p1-1-real-local-assistant-updated' }],
        });
        const readA0 = await svc.sessionData.history.readTurn('a-enc-old-0');
        expect(readA0.state).toBe('ready');
        if (readA0.state === 'ready') {
          expect(readA0.turn.role).toBe('assistant');
          expect(JSON.stringify(readA0.turn.items)).toContain('p1-1-real-local-assistant-updated');
        }
      } finally {
        await svc.dispose();
      }
    }

    {
      let releaseGate!: () => void;
      const gate = new Promise<void>((resolve) => {
        releaseGate = resolve;
      });
      let enteredGate!: () => void;
      const onEntered = new Promise<void>((resolve) => {
        enteredGate = resolve;
      });
      let gated = false;
      const svc = await openPartialOwner(async () => {
        if (!gated) {
          gated = true;
          enteredGate();
          await gate;
        }
      });
      try {
        const cp0 = await svc.sessionData.history.getCheckpoint!();
        const pCatchup = svc.readHistoryCatchup!({
          kind: 'readChanges',
          checkpoint: cp0,
          includeBodiesFrom: 0,
          inlineOnly: true,
        });
        await onEntered;
        const pWrite = svc.sessionData.commands.appendTurn({
          id: 'u-enc-p1-2-concurrent',
          role: 'user',
          userId: 'user-d6',
          timestamp: '2026-12-08T02:20:00.000Z',
          status: 'pending',
          items: [{ type: 'text', text: 'p1-2-concurrent-write' }],
          fileDiff: [],
        });
        releaseGate();
        const [catchupResp] = await Promise.all([pCatchup, pWrite]);
        expect(catchupResp?.success).toBe(true);
        const readNew = await svc.sessionData.history.readTurn('u-enc-p1-2-concurrent');
        expect(readNew.state).toBe('ready');
      } finally {
        await svc.dispose();
      }
    }
  }, 90_000);
});
