import { existsSync } from 'node:fs';
import { mkdir } from 'node:fs/promises';
import path from 'node:path';
import Database from 'better-sqlite3';
import { RepoRpcError, type RoomKey } from '@loro-dev/loro-repo-client';
import type { LoroRepo } from 'loro-repo';
import { Identity, decodeJson } from '@loro-dev/roost';
import { toApplicationJson } from '@loro-dev/roost/lody-history';
import { RoostNativeClient } from '@loro-dev/roost-node';
import {
  getLoroSessionHistoryStreamId,
  getSessionIdFromRoomId,
  isSessionDocRoomId,
  type SessionMeta,
  type WorkspaceId,
} from '@lody/shared';
import { NativeMigrationDeferredError } from '@lody/shared/native-legacy-backlog';
import {
  isLegacyRoomPublished,
  listNativeRoostStreamIds,
  nativeLocalImportOptions,
  nativeRoomEncryption,
  nativeWriteOptions,
  nativeWriterState,
  recordNativeRoostStream,
  withNativeWriter,
  type NativeRoostRepoClient,
} from '@lody/shared/node/native-repo';
import { ROOST_HISTORY_GENERATION_NEXT_KEY } from './roost-history-generation';
import { ROOST_STREAMS_EXPLICIT_SYNCED_TABLE } from './roost-streams-sync';
import { loadRoostOwnerSeedLegacy } from './roost-writer-identity';

const MAX_EXPORT_UPDATES_PAGE = 4096;
const MAX_HEADERS_PAGE = 256;
const MAX_IMPORT_CHUNK_BYTES = 4 * 1024 * 1024;
const COVERAGE_SPACE_NAME = 'rsync_cov';
const COVERAGE_CLOSED_TAG = 0x02;

const roostRoom = (id: string): RoomKey => ({ kind: 'roost_stream', id });
const toB64 = (bytes: Uint8Array): string => Buffer.from(bytes).toString('base64');
const fromB64 = (value: string): Uint8Array => Uint8Array.from(Buffer.from(value, 'base64'));
const bytesToHex = (bytes: Uint8Array): string => Buffer.from(bytes).toString('hex');

const isRoomNotFound = (error: unknown): boolean =>
  (error instanceof RepoRpcError ||
    (error instanceof Error &&
      error.name === 'RepoRpcError' &&
      typeof (error as Error & { code?: unknown }).code === 'string')) &&
  (error as Error & { code: string }).code === 'room_not_found';

function parseRoostSpaceStreamId(spaceName: string): string | null {
  const sep = spaceName.indexOf(':');
  if (sep <= 0) return null;
  const len = Number(spaceName.slice(0, sep));
  if (!Number.isInteger(len) || len <= 0) return null;
  const start = sep + 1;
  const end = start + len;
  if (end >= spaceName.length || spaceName[end] !== ':') return null;
  return spaceName.slice(start, end);
}

/**
 * Enumerates every Roost stream id belonging to `workspaceId` stored in a legacy
 * `roost-history.sqlite3` database (including rotated `:generation:` streams).
 */
export function discoverLegacyRoostStreamIds(roostDbPath: string, workspaceId: string): string[] {
  if (!existsSync(roostDbPath)) return [];
  const prefix = `${workspaceId}:sh:`;
  const db = new Database(roostDbPath, { readonly: true, fileMustExist: true });
  try {
    const hasSpaces = db
      .prepare("SELECT 1 FROM sqlite_schema WHERE type = 'table' AND name = 'roost_spaces'")
      .get();
    if (!hasSpaces) return [];
    const rows = db.prepare('SELECT name FROM roost_spaces').all() as Array<{ name: string }>;
    const ids = new Set<string>();
    for (const row of rows) {
      const streamId = parseRoostSpaceStreamId(row.name);
      if (streamId && streamId.startsWith(prefix)) ids.add(streamId);
    }
    return [...ids].sort();
  } finally {
    db.close();
  }
}

/**
 * Loads all sealed turns confirmed closed in legacy `rsync_cov` (`[0x02]` prefix) for
 * `targetStreamIds` in a single bounded range scan, indexed as
 * `streamId -> remoteHex -> Set<turnHex>`. Readonly; never mutates the legacy SQLite DB.
 */
function loadLegacyConfirmedTurnsIndex(
  roostDbPath: string,
  targetStreamIds: ReadonlySet<string>
): Map<string, Map<string, Set<string>>> {
  const index = new Map<string, Map<string, Set<string>>>();
  if (targetStreamIds.size === 0 || !existsSync(roostDbPath)) return index;
  const db = new Database(roostDbPath, { readonly: true, fileMustExist: true });
  try {
    const space = db
      .prepare('SELECT id FROM roost_spaces WHERE name = ?')
      .get(COVERAGE_SPACE_NAME) as { id: number } | undefined;
    if (!space) return index;
    const rows = db
      .prepare("SELECT key FROM roost_kv WHERE space_id = ? AND key >= X'02' AND key < X'03'")
      .all(space.id) as Array<{ key: Buffer }>;
    for (const { key } of rows) {
      // [0x02] || remote[16] || gen_len[1] || gen[gen_len] || source_tag[1] || stream_len[4 BE] || stream || turn[16]
      if (key.length < 1 + 16 + 1 + 1 + 4 + 16) continue;
      if (key[0] !== COVERAGE_CLOSED_TAG) continue;
      const genLen = key[17]!;
      const streamLenOffset = 18 + genLen + 1;
      if (streamLenOffset + 4 + 16 > key.length) continue;
      const streamLen = key.readUInt32BE(streamLenOffset);
      const streamStart = streamLenOffset + 4;
      const streamEnd = streamStart + streamLen;
      if (streamEnd + 16 !== key.length) continue;
      const streamId = key.subarray(streamStart, streamEnd).toString('utf8');
      if (!targetStreamIds.has(streamId)) continue;
      const remoteHex = key.subarray(1, 17).toString('hex');
      const turnHex = key.subarray(streamEnd, streamEnd + 16).toString('hex');
      let byRemote = index.get(streamId);
      if (!byRemote) {
        byRemote = new Map();
        index.set(streamId, byRemote);
      }
      let turns = byRemote.get(remoteHex);
      if (!turns) {
        turns = new Set();
        byRemote.set(remoteHex, turns);
      }
      turns.add(turnHex);
    }
    return index;
  } finally {
    db.close();
  }
}

function isExportBatchSizeError(error: unknown): boolean {
  if (isRoomNotFound(error)) return false;
  const parts: string[] = [];
  if (error instanceof Error) parts.push(error.message);
  if (
    error &&
    typeof error === 'object' &&
    'detail' in error &&
    typeof (error as { detail?: unknown }).detail === 'string'
  ) {
    parts.push((error as { detail: string }).detail);
  }
  const text = parts.join(' ');
  return /frame budget|frame.*(?:too large|out of bounds|exceeds)|exceeds.*(?:budget|limit|max|size)|batch.*(?:too large|exceeds|limit)|maxQueuedBytes/i.test(
    text
  );
}

const LEGACY_ROOST_HOST_SIZE_ERROR_CODES = new Set(['invalid', 'messageLimit', 'unknownOutcome']);

function isLegacyRoostExportSizeError(error: unknown): boolean {
  if (isExportBatchSizeError(error)) return true;
  if (error instanceof Error && 'code' in error) {
    const code = (error as Error & { code?: unknown }).code;
    if (
      typeof code === 'string' &&
      LEGACY_ROOST_HOST_SIZE_ERROR_CODES.has(code) &&
      (error.name === 'RoostHostError' || error.message === code)
    ) {
      return true;
    }
  }
  return false;
}

export async function exportLegacyTurnUpdatesAdaptive(
  legacyStream: ReturnType<RoostNativeClient['stream']>,
  turnId: Uint8Array,
  nextSeq: bigint
): Promise<Uint8Array[]> {
  const batches: Uint8Array[] = [];
  let fromSeq = 0n;
  let pageLimit = BigInt(MAX_EXPORT_UPDATES_PAGE);
  while (fromSeq < nextSeq) {
    const remaining = nextSeq - fromSeq;
    let limit = remaining < pageLimit ? remaining : pageLimit;
    for (;;) {
      try {
        const batch = await legacyStream.exportUpdates(turnId, fromSeq, limit);
        if (batch.byteLength > MAX_IMPORT_CHUNK_BYTES && limit > 1n) {
          limit = limit / 2n;
          if (limit < 1n) limit = 1n;
          continue;
        }
        if (batch.byteLength > 0) batches.push(batch);
        fromSeq += limit;
        const grown = limit * 2n;
        const cap = BigInt(MAX_EXPORT_UPDATES_PAGE);
        pageLimit = grown > cap ? cap : grown;
        break;
      } catch (error) {
        if (limit > 1n && isLegacyRoostExportSizeError(error)) {
          limit = limit / 2n;
          if (limit < 1n) limit = 1n;
          continue;
        }
        throw error;
      }
    }
  }
  return batches;
}

async function exportNativeTurnUpdatesAdaptive(
  client: NativeRoostRepoClient,
  workspaceId: string,
  room: RoomKey,
  turnIdHex: string,
  nextSeq: bigint
): Promise<Uint8Array[]> {
  const batches: Uint8Array[] = [];
  let fromSeq = 0n;
  let pageLimit = MAX_EXPORT_UPDATES_PAGE;
  while (fromSeq < nextSeq) {
    const remaining = nextSeq - fromSeq;
    let limit = remaining > BigInt(pageLimit) ? pageLimit : Number(remaining);
    for (;;) {
      try {
        const batchResp = await client.roostRead(workspaceId, room, {
          kind: 'export_updates',
          turn_id: turnIdHex,
          from: fromSeq.toString(),
          limit,
        });
        const batchData = unwrapQueryData<{ readonly batch_b64: string }>(batchResp.value);
        const bytes = fromB64(batchData.batch_b64);
        if (bytes.byteLength > MAX_IMPORT_CHUNK_BYTES && limit > 1) {
          limit = Math.max(1, Math.floor(limit / 2));
          continue;
        }
        if (bytes.byteLength > 0) batches.push(bytes);
        fromSeq += BigInt(limit);
        pageLimit = Math.min(MAX_EXPORT_UPDATES_PAGE, limit * 2);
        break;
      } catch (error) {
        if (limit > 1 && isExportBatchSizeError(error)) {
          limit = Math.max(1, Math.floor(limit / 2));
          continue;
        }
        throw error;
      }
    }
  }
  return batches;
}

async function importRoostBatchesChunked(
  client: NativeRoostRepoClient,
  workspaceId: string,
  room: RoomKey,
  batches: readonly Uint8Array[],
  mode: 'plain' | 'confirmed' | 'unconfirmed',
  isEncrypted = false
): Promise<void> {
  if (batches.length === 0) return;
  let chunk: Uint8Array[] = [];
  let chunkBytes = 0;
  const flush = async () => {
    if (chunk.length === 0) return;
    const toSend = chunk;
    chunk = [];
    chunkBytes = 0;
    if (mode === 'unconfirmed') {
      if (isEncrypted && !nativeWriteOptions(client, workspaceId).writer) {
        throw new Error(
          'native_roost_migration_writer_missing: encrypted unconfirmed Roost import requires a bound writer'
        );
      }
      await withNativeWriter(client, workspaceId, () =>
        client.importRoomState(workspaceId, room, {
          updates: toSend,
          ...nativeLocalImportOptions(client, workspaceId),
          enqueueOutbox: true,
        })
      );
    } else {
      await client.importRoomState(workspaceId, room, {
        updates: toSend,
        enqueueOutbox: false,
        ...(mode === 'confirmed' ? { markConfirmed: true } : {}),
      });
    }
  };
  for (const batch of batches) {
    if (chunk.length > 0 && chunkBytes + batch.byteLength > MAX_IMPORT_CHUNK_BYTES) {
      await flush();
    }
    chunk.push(batch);
    chunkBytes += batch.byteLength;
    if (chunkBytes >= MAX_IMPORT_CHUNK_BYTES) {
      await flush();
    }
  }
  await flush();
}

function isRoutableRoostStreamId(workspaceId: string, streamId: string): boolean {
  const prefix = `${workspaceId}:sh:`;
  if (!streamId.startsWith(prefix)) return false;
  const rest = streamId.slice(prefix.length);
  return rest.length > 0 && !rest.includes(':');
}

type RawHeader = {
  readonly turn_id: string;
  readonly next_seq: string;
};
type RawHeaderResult =
  | { readonly status: 'found'; readonly header: RawHeader }
  | { readonly status: 'not_found'; readonly turn_id: string }
  | { readonly status: 'incomplete'; readonly turn_id: string; readonly header: RawHeader | null };

function unwrapQueryData<T>(value: unknown): T {
  const envelope = value as { readonly data?: T } | null | undefined;
  if (!envelope || typeof envelope !== 'object' || !('data' in envelope)) {
    throw new Error('Invalid native Roost query response envelope');
  }
  return envelope.data as T;
}

/**
 * Losslessly migrates every unpublished legacy `roost-history.sqlite3` stream for
 * `workspaceId` into the native `loro-repo` engine via `ImportRoomState` (`RST1`).
 *
 * - Preserves exact TurnIds, signatures, and foreign E2EE authorship (never re-signs).
 * - Foreign turns and already-confirmed cloud turns import with `enqueueOutbox: false`.
 * - Unconfirmed local turns on cloud/E2EE workspaces import with `enqueueOutbox: true`
 *   and K1 writer binding so the engine uploads them without re-uploading confirmed state.
 * - Writes per-stream migration markers in `MIGRATIONS_ROOM` so upgrades from an older
 *   native engine automatically catch up without re-migrating already-published streams.
 */
export async function importLegacyRoostStreams(options: {
  readonly client: NativeRoostRepoClient;
  readonly workspaceId: string;
  readonly roostDbPath: string;
  readonly isCloudSynced: boolean;
  readonly isEncrypted: boolean;
  readonly source: string;
}): Promise<number> {
  const { client, workspaceId, roostDbPath, isCloudSynced, isEncrypted, source } = options;
  const discovered = discoverLegacyRoostStreamIds(roostDbPath, workspaceId);
  if (discovered.length === 0) return 0;

  const unpublished: string[] = [];
  for (const streamId of discovered) {
    const published = await isLegacyRoomPublished(client, workspaceId, roostRoom(streamId), source);
    if (!published) unpublished.push(streamId);
  }
  if (unpublished.length === 0) return 0;

  const routableUnpublished = new Set(
    isCloudSynced
      ? unpublished.filter((streamId) => isRoutableRoostStreamId(workspaceId, streamId))
      : []
  );
  const confirmedTurnsByStream = loadLegacyConfirmedTurnsIndex(roostDbPath, routableUnpublished);

  const seed = await loadRoostOwnerSeedLegacy(roostDbPath);
  const localOwnerHex = bytesToHex(Identity.fromSeed(seed).owner());
  const legacyClient = new RoostNativeClient({
    dbPath: roostDbPath,
    seed,
    allowedOwners: 'any',
    maxQueuedRequests: 32,
    maxQueuedBytes: 40 * 1024 * 1024,
  });
  try {
    await legacyClient.ready;
    const encryption = nativeRoomEncryption(client, workspaceId);
    let importedCount = 0;

    for (const streamId of unpublished) {
      const legacyStream = legacyClient.stream(streamId);
      const [nextGenPointer] = await legacyStream.readIndex([ROOST_HISTORY_GENERATION_NEXT_KEY]);
      const isRetired = nextGenPointer !== null && nextGenPointer !== undefined;
      const routable = isRoutableRoostStreamId(workspaceId, streamId);
      const canSyncToCloud = isCloudSynced && routable && !isRetired;

      // Determine confirmed sealed turns from the pre-indexed legacy ExplicitSync coverage.
      const confirmedTurns = new Set<string>();
      if (canSyncToCloud) {
        const byRemote = confirmedTurnsByStream.get(streamId);
        if (byRemote && byRemote.size > 0) {
          const syncedRows = await legacyStream.scanIndex(
            ROOST_STREAMS_EXPLICIT_SYNCED_TABLE,
            new Uint8Array(),
            1001n
          );
          for (const row of syncedRows) {
            if (row.key.byteLength !== 16) continue;
            const turns = byRemote.get(bytesToHex(row.key));
            if (turns) {
              for (const turnHex of turns) confirmedTurns.add(turnHex);
            }
          }
        }
      }

      const confirmedBatches: Uint8Array[] = [];
      const unconfirmedBatches: Uint8Array[] = [];
      let after: Uint8Array | null = null;
      for (;;) {
        const page = await legacyStream.turnHeadersAfter(after, BigInt(MAX_HEADERS_PAGE));
        if (page.length === 0) break;
        for (const item of page) {
          const header =
            item.kind === 'found' ? item.turn : item.kind === 'incomplete' ? item.prefix : null;
          if (!header || header.nextSeq <= 0n) continue;
          const turnIdHex = bytesToHex(header.turnId);
          const isLocalAuthored = bytesToHex(header.owner) === localOwnerHex;
          const needsOutbox =
            canSyncToCloud &&
            isLocalAuthored &&
            !(header.sealed !== null && confirmedTurns.has(turnIdHex));
          if (needsOutbox && isEncrypted) {
            const writerState = nativeWriterState(client, workspaceId);
            if (writerState === 'pending') {
              throw new NativeMigrationDeferredError('keys_not_installed');
            }
            if (writerState !== 'bound') {
              throw new Error(
                `native_roost_migration_writer_not_bound: cannot migrate unconfirmed encrypted Roost turns while writer is ${writerState}`
              );
            }
          }
          const target = needsOutbox ? unconfirmedBatches : confirmedBatches;
          const turnBatches = await exportLegacyTurnUpdatesAdaptive(
            legacyStream,
            header.turnId,
            header.nextSeq
          );
          for (const batch of turnBatches) target.push(batch);
        }
        if (page.length < MAX_HEADERS_PAGE) break;
        const last = page.at(-1)!;
        const nextAfter = last.kind === 'found' ? last.turn.turnId : last.turnId;
        if (after && bytesToHex(nextAfter) === bytesToHex(after)) break;
        after = nextAfter;
      }

      const room = roostRoom(streamId);
      if (
        confirmedBatches.length > 0 ||
        unconfirmedBatches.length > 0 ||
        (nextGenPointer !== null && nextGenPointer !== undefined)
      ) {
        await client.createRoom(workspaceId, room, encryption);
        await importRoostBatchesChunked(
          client,
          workspaceId,
          room,
          confirmedBatches,
          canSyncToCloud ? 'confirmed' : 'plain',
          false
        );
        await importRoostBatchesChunked(
          client,
          workspaceId,
          room,
          unconfirmedBatches,
          'unconfirmed',
          isEncrypted
        );
        if (nextGenPointer !== null && nextGenPointer !== undefined) {
          const current = unwrapQueryData<{ readonly values_b64: readonly (string | null)[] }>(
            (
              await client.roostRead(workspaceId, room, {
                kind: 'index_read',
                keys: [
                  {
                    table: ROOST_HISTORY_GENERATION_NEXT_KEY.table,
                    key_b64: toB64(ROOST_HISTORY_GENERATION_NEXT_KEY.key),
                  },
                ],
              })
            ).value
          ).values_b64[0];
          if (current === null || current === undefined) {
            await client.roostCompareAndWriteIndex(
              workspaceId,
              room,
              [
                {
                  table: ROOST_HISTORY_GENERATION_NEXT_KEY.table,
                  key: ROOST_HISTORY_GENERATION_NEXT_KEY.key,
                  value: null,
                },
              ],
              [
                {
                  table: ROOST_HISTORY_GENERATION_NEXT_KEY.table,
                  key: ROOST_HISTORY_GENERATION_NEXT_KEY.key,
                  value: nextGenPointer,
                },
              ]
            );
          }
        }
        importedCount += 1;
      }

      await recordNativeRoostStream(client, workspaceId, streamId, source);
    }

    return importedCount;
  } finally {
    await legacyClient.close();
  }
}

/**
 * Losslessly writes every native `roost_stream` room belonging to `workspaceId` back
 * into a legacy `roost-history.sqlite3` database (preserving exact TurnIds, signatures,
 * foreign authorship, and `lody_history_generation_v1['next']` generation chains).
 *
 * Read-only against the native engine: never creates rooms or mutates markers.
 */
export async function exportNativeRoostStreamsToLegacy(options: {
  readonly client: NativeRoostRepoClient;
  readonly workspaceId: string;
  readonly legacyRepo: LoroRepo;
  readonly roostDbPath: string;
}): Promise<number> {
  const { client, workspaceId, legacyRepo, roostDbPath } = options;
  const queue: string[] = [];
  const seen = new Set<string>();
  const enqueue = (streamId: string) => {
    if (!seen.has(streamId)) {
      seen.add(streamId);
      queue.push(streamId);
    }
  };

  for (const streamId of await listNativeRoostStreamIds(client, workspaceId)) {
    enqueue(streamId);
  }
  for (const row of await legacyRepo.listDoc()) {
    if (row.deleted || !isSessionDocRoomId(row.docId)) continue;
    const meta = row.meta as Partial<SessionMeta> | undefined;
    if (meta?.historyBackend !== 'roost') continue;
    const sessionId = getSessionIdFromRoomId(row.docId);
    if (sessionId) enqueue(getLoroSessionHistoryStreamId(workspaceId as WorkspaceId, sessionId));
  }

  if (queue.length === 0) return 0;

  type ExportedStream = {
    readonly streamId: string;
    readonly batches: Uint8Array[];
    readonly nextGenPointer: Uint8Array | null;
  };
  const exported: ExportedStream[] = [];

  for (let idx = 0; idx < queue.length; idx += 1) {
    const streamId = queue[idx]!;
    const room = roostRoom(streamId);
    const batches: Uint8Array[] = [];
    let after = '00000000000000000000000000000000';
    let roomExists = true;

    for (;;) {
      let response;
      try {
        response = await client.roostRead(workspaceId, room, {
          kind: 'headers',
          after,
          limit: MAX_HEADERS_PAGE,
        });
      } catch (error) {
        if (isRoomNotFound(error)) {
          roomExists = false;
          break;
        }
        throw error;
      }
      const data = unwrapQueryData<{ readonly headers: readonly RawHeaderResult[] }>(
        response.value
      );
      if (data.headers.length === 0) break;
      for (const item of data.headers) {
        const header =
          item.status === 'found' ? item.header : item.status === 'incomplete' ? item.header : null;
        if (!header) continue;
        const nextSeq = BigInt(header.next_seq);
        if (nextSeq <= 0n) continue;
        const turnBatches = await exportNativeTurnUpdatesAdaptive(
          client,
          workspaceId,
          room,
          header.turn_id,
          nextSeq
        );
        for (const bytes of turnBatches) batches.push(bytes);
      }
      if (data.headers.length < MAX_HEADERS_PAGE) break;
      const last = data.headers.at(-1)!;
      const nextAfter = last.status === 'found' ? last.header.turn_id : last.turn_id;
      if (nextAfter === after) break;
      after = nextAfter;
    }

    if (!roomExists) continue;

    let nextGenPointer: Uint8Array | null = null;
    const indexResp = await client.roostRead(workspaceId, room, {
      kind: 'index_read',
      keys: [
        {
          table: ROOST_HISTORY_GENERATION_NEXT_KEY.table,
          key_b64: toB64(ROOST_HISTORY_GENERATION_NEXT_KEY.key),
        },
      ],
    });
    const rawPointer = unwrapQueryData<{ readonly values_b64: readonly (string | null)[] }>(
      indexResp.value
    ).values_b64[0];
    if (typeof rawPointer === 'string') {
      nextGenPointer = fromB64(rawPointer);
      // Discover rotated child generation stream id from activation turn if present.
      if (nextGenPointer.byteLength === 16) {
        const turnResp = await client.roostRead(workspaceId, room, {
          kind: 'turns',
          turn_ids: [bytesToHex(nextGenPointer)],
        });
        const turnItem = unwrapQueryData<{
          readonly turns: ReadonlyArray<
            | { readonly status: 'found'; readonly turn: { readonly content_json: string } }
            | { readonly status: 'not_found' | 'incomplete' }
          >;
        }>(turnResp.value).turns[0];
        if (turnItem?.status === 'found') {
          try {
            const decoded = toApplicationJson(
              decodeJson(new TextEncoder().encode(turnItem.turn.content_json))
            );
            if (
              decoded &&
              typeof decoded === 'object' &&
              !Array.isArray(decoded) &&
              typeof (decoded as { next?: unknown }).next === 'string'
            ) {
              enqueue((decoded as { next: string }).next);
            }
          } catch {
            // Malformed activation JSON does not block exporting raw turns.
          }
        }
      }
    }

    if (batches.length > 0 || nextGenPointer !== null) {
      exported.push({ streamId, batches, nextGenPointer });
    }
  }

  if (exported.length === 0) return 0;

  await mkdir(path.dirname(roostDbPath), { recursive: true });
  const seed = await loadRoostOwnerSeedLegacy(roostDbPath);
  const legacyClient = new RoostNativeClient({
    dbPath: roostDbPath,
    seed,
    allowedOwners: 'any',
    maxQueuedRequests: 32,
    maxQueuedBytes: 40 * 1024 * 1024,
  });
  try {
    await legacyClient.ready;
    for (const item of exported) {
      const legacyStream = legacyClient.stream(item.streamId);
      for (const batch of item.batches) {
        const report = await legacyStream.importPartialBatch(batch);
        const rejected = report.statuses.find((status) => status.kind === 'rejected');
        if (rejected && rejected.kind === 'rejected') {
          throw new Error(
            `Legacy Roost write-back rejected frame for ${item.streamId}: ${rejected.reason}`
          );
        }
      }
      if (item.nextGenPointer !== null) {
        const [existing] = await legacyStream.readIndex([ROOST_HISTORY_GENERATION_NEXT_KEY]);
        if (existing === null || existing === undefined) {
          await legacyStream.compareAndWriteIndex(
            [{ ...ROOST_HISTORY_GENERATION_NEXT_KEY, value: null }],
            [{ ...ROOST_HISTORY_GENERATION_NEXT_KEY, value: item.nextGenPointer }]
          );
        }
      }
    }
    return exported.length;
  } finally {
    await legacyClient.close();
  }
}
