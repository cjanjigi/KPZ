import { spawnSync } from 'node:child_process';
import { closeSync, createReadStream, mkdtempSync, openSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { createInterface } from 'node:readline';

const [group, manifest = new URL('./con-leche-targets.json', import.meta.url)] = process.argv.slice(2);
const groups = JSON.parse(readFileSync(manifest, 'utf8'));
if (!Object.hasOwn(groups, group)) {
  throw new Error(`Usage: node scripts/check-con-leche.mjs GROUP [TARGETS_JSON]. Groups: ${Object.keys(groups).join(', ')}`);
}
const targets = Object.entries(groups[group]);
if (!targets.length || targets.some(([, theorems]) => !theorems.length)) {
  throw new Error('Each check group and module must list at least one theorem.');
}

function run(command, args, stdio = 'inherit') {
  const result = spawnSync(command, args, {
    encoding: 'utf8', stdio, env: { ...process.env, LEAN_ABORT_ON_PANIC: '1' },
  });
  if (result.error) throw result.error;
  if (result.status !== 0) throw new Error(`${command} failed (${result.signal ?? result.status})`);
  return result.stdout;
}

async function checkExport(file, theorems) {
  const names = new Map([[0, '']]);
  const remaining = new Set(theorems);
  const allowedAxioms = new Set(['propext', 'Classical.choice', 'Quot.sound']);
  const lines = createInterface({ input: createReadStream(file), crlfDelay: Infinity });
  for await (const line of lines) {
    const row = JSON.parse(line);
    const part = row.str ?? row.num;
    if (part) {
      const prefix = names.get(part.pre);
      if (prefix === undefined) throw new Error(`Unresolved export name prefix ${part.pre}`);
      names.set(row.in, [prefix, part.str ?? part.num].filter(word => word !== '').join('.'));
    }
    if (row.thm) remaining.delete(names.get(row.thm.name));
    if (row.axiom) {
      const axiom = names.get(row.axiom.name);
      if (!allowedAxioms.has(axiom)) throw new Error(`Unexpected axiom in export: ${axiom ?? row.axiom.name}`);
    }
  }
  if (remaining.size) throw new Error(`Missing theorem proofs in export: ${[...remaining].join(', ')}`);
}

const toolchainBin = dirname(run('elan', ['which', 'lean'], ['ignore', 'pipe', 'inherit']).trim());
const scratch = mkdtempSync(join(tmpdir(), 'kpz-con-leche-'));
const exportFile = join(scratch, 'proofs.ndjson');
try {
  run('lake', ['build', '--fail-fast', ...targets.map(([module]) => `+${module}`)]);
  for (const [module, theorems] of targets) {
    console.log(`Checking ${module}: ${theorems.join(', ')}`);
    const output = openSync(exportFile, 'w');
    try {
      run('lake', ['env', join(toolchainBin, 'leanexport'), module, '--', ...theorems], ['ignore', output, 'inherit']);
    } finally {
      closeSync(output);
    }
    await checkExport(exportFile, theorems);
    run(join(toolchainBin, 'con-leche'), ['--verified', '--jobs=2', '--progress=25000', exportFile]);
  }
} finally {
  rmSync(scratch, { recursive: true });
}
