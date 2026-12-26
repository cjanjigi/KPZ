import { spawnSync } from 'node:child_process';
import { closeSync, createReadStream, mkdtempSync, openSync, readFileSync, rmSync, statSync } from 'node:fs';
import { constants as osConstants, tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { createInterface } from 'node:readline';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('..', import.meta.url));
const helper = fileURLToPath(new URL('./export-con-leche.lean', import.meta.url));
const allowedAxioms = new Set([
  ['propext'], ['Classical', 'choice'], ['Quot', 'sound'],
].map(parts => JSON.stringify(parts)));
const exportLimitKiB = 768 * 1024;

function spawnInRepo(command, args, stdio) {
  const result = spawnSync(command, args, {
    cwd: root,
    encoding: 'utf8',
    maxBuffer: 16 * 1024 * 1024,
    stdio,
    env: { ...process.env, LEAN_ABORT_ON_PANIC: '1' },
  });
  if (result.error) throw result.error;
  return result;
}

function run(command, args, stdio = 'inherit') {
  const result = spawnInRepo(command, args, stdio);
  if (result.status !== 0) throw new Error(`${command} failed (${result.signal ?? result.status})`);
  return result.stdout;
}

function moduleShards() {
  // Every tracked Lean source is a module except Lake's configuration and
  // the exporter program itself. An unbuildable module fails its CI shard.
  const files = run('git', [
    'ls-files', '-z', '--', '*.lean', ':!lakefile.lean', ':!scripts/export-con-leche.lean',
  ], ['ignore', 'pipe', 'inherit']).split('\0').filter(Boolean);
  const modules = files.map(file => file.slice(0, -5).replaceAll('/', '.'));
  if (!modules.length || new Set(modules).size !== modules.length) {
    throw new Error('Expected a nonempty list of distinct Lean modules.');
  }
  // Keep files near each other in the source tree together so a shard can
  // share imported declarations in one export. Keep GitHub's matrix bounded.
  const shardSize = Math.max(128, Math.ceil(modules.length / 128));
  const shards = [];
  for (let first = 0; first < modules.length; first += shardSize) {
    shards.push(modules.slice(first, first + shardSize));
  }
  return shards;
}

async function checkExport(file, theorems) {
  const names = new Map();
  const expected = new Map(theorems.map(({ id, name }) => [id, name]));
  const lines = createInterface({ input: createReadStream(file), crlfDelay: Infinity });
  for await (const line of lines) {
    const row = JSON.parse(line);
    const part = row.str ?? row.num;
    if (part) {
      names.set(row.in, [part.pre, part.str ?? part.i]);
    }
    if (row.thm) expected.delete(row.thm.name);
    if (row.axiom) {
      const parts = [];
      let index = row.axiom.name;
      while (index !== 0) {
        const entry = names.get(index);
        if (!entry) throw new Error(`Unresolved export name index ${index}`);
        parts.unshift(entry[1]);
        index = entry[0];
      }
      if (row.axiom.isUnsafe || !allowedAxioms.has(JSON.stringify(parts))) {
        const name = parts.map(part => typeof part === 'string' && part.includes('.') ? `«${part}»` : part);
        throw new Error(`Unexpected axiom in export: ${name.join('.')}`);
      }
    }
  }
  if (expected.size) {
    const missing = [...expected.values()].slice(0, 10);
    throw new Error(`Missing ${expected.size} theorem proofs from export: ${missing.join(', ')}`);
  }
}

async function checkModules(modules) {
  const toolchainBin = dirname(run('elan', ['which', 'lean'], ['ignore', 'pipe', 'inherit']).trim());
  const scratch = mkdtempSync(join(tmpdir(), 'kpz-con-leche-'));
  const exports = join(scratch, 'proofs.ndjson');
  const manifest = join(scratch, 'declarations.json');
  const countFile = join(scratch, 'theorem-count');

  async function checkBatch(batch, first = 0, last = null) {
    console.log(`Checking ${batch.length} modules from ${batch[0]} to ${batch.at(-1)}${last === null ? '' : `, theorems [${first}, ${last})`}.`);
    // Bound the file on disk as it is written. Bash's non-POSIX unit for
    // ulimit -f is KiB. Each retry starts with a fresh output stream.
    const output = openSync(exports, 'w');
    let result;
    try {
      result = spawnInRepo('bash', [
        '-c', 'unset POSIXLY_CORRECT; ulimit -f "$1" || exit; shift; exec "$@"',
        'bounded-lean-export', String(exportLimitKiB),
        'lake', 'env', 'lean', '--run', helper, manifest, countFile, String(first), String(last ?? '-'), ...batch,
      ], ['ignore', output, 'inherit']);
    } finally {
      closeSync(output);
    }
    if (result.status !== 0) {
      const fileLimit = result.signal === 'SIGXFSZ'
        || result.status === 128 + osConstants.signals.SIGXFSZ
        || statSync(exports).size >= exportLimitKiB * 1024;
      if (!fileLimit) {
        throw new Error(`Lean export failed (${result.signal ?? result.status})`);
      }
      const limit = `${exportLimitKiB / 1024} MiB`;
      if (batch.length > 1) {
        console.log(`Export exceeded ${limit}. Splitting this batch by module.`);
        const middle = Math.floor(batch.length / 2);
        await checkBatch(batch.slice(0, middle));
        await checkBatch(batch.slice(middle));
      } else {
        const end = last ?? Number(readFileSync(countFile, 'utf8'));
        if (!Number.isSafeInteger(end) || end - first < 2) {
          throw new Error(`Theorem index ${first} of ${batch[0]} requires an export larger than ${limit}.`);
        }
        console.log(`Export exceeded ${limit}. Splitting this module by theorem index.`);
        const middle = first + Math.floor((end - first) / 2);
        await checkBatch(batch, first, middle);
        await checkBatch(batch, middle, end);
      }
      return;
    }
    const theorems = JSON.parse(readFileSync(manifest, 'utf8'));
    const end = last ?? Number(readFileSync(countFile, 'utf8'));
    if (!Number.isSafeInteger(end) || theorems.length !== end - first) {
      throw new Error(`Expected ${end - first} theorem roots, found ${theorems.length}.`);
    }
    await checkExport(exports, theorems);
    console.log(`Exported ${theorems.length} theorems with their dependencies from ${batch.length} modules.`);
    if (theorems.length) {
      run(join(toolchainBin, 'con-leche'), ['--verified', '--jobs=2', '--progress=25000', exports]);
    }
  }

  try {
    await checkBatch(modules);
  } finally {
    rmSync(scratch, { recursive: true });
  }
}

const [command, ...args] = process.argv.slice(2);
if (command === '--plan' && !args.length) {
  console.log(JSON.stringify({ shard: moduleShards().map((_, index) => index) }));
} else if (['--targets', '--shard'].includes(command) && args.length === 1 && /^\d+$/.test(args[0])) {
  const modules = moduleShards()[Number(args[0])];
  if (!modules) throw new Error(`Unknown shard ${args[0]}.`);
  if (command === '--targets') console.log(modules.map(name => `+${name}`).join('\n'));
  else await checkModules(modules);
} else if (command === '--modules' && args.length && args.every(name => !name.startsWith('-'))) {
  await checkModules([...new Set(args)]);
} else {
  throw new Error('Usage: node scripts/check-con-leche.mjs --plan | --targets N | --shard N | --modules MODULE...');
}
