/* Show how the results of the maps differ from an earlier revision: new and removed results, changed
   coverage labels, and results that are stated by other declarations than before.

     node scripts/compare-results.mjs REF      for example origin/main */

import { execFileSync } from 'node:child_process';
import { readFileSync, readdirSync } from 'node:fs';

const reference = process.argv[2];
if (!reference) throw new Error('Usage: node scripts/compare-results.mjs REF');
const at = file => new URL(`../${file}`, import.meta.url);
const old = file => { try { return JSON.parse(execFileSync('git', ['show', `${reference}:${file}`], { cwd: at('.'), encoding: 'utf8', maxBuffer: 1 << 28, stdio: ['ignore', 'pipe', 'ignore'] })); } catch { return null; } };
const present = file => { try { return JSON.parse(readFileSync(at(file), 'utf8')); } catch { return null; } };
let changes = 0;
const say = text => { changes++; console.log(`  ${text}`); };

for (const name of readdirSync(at('docs/graphs/paper-results')).filter(file => file.endsWith('.json'))) {
  const files = [`docs/graphs/paper-results/${name}`, `docs/graphs/statements/${name}`];
  const [mapBefore, statedBefore] = files.map(old), [map, stated] = files.map(present);
  console.log(name.replace('.json', ''));
  if (!mapBefore) { say('new paper'); continue; }
  const before = new Map(mapBefore.results.map(result => [result.id, result])), now = new Map(map.results.map(result => [result.id, result]));
  for (const [id, result] of before) if (!now.has(id)) say(`${result.label}: removed. Its address on the site no longer works.`);
  for (const [id, result] of now) {
    const earlier = before.get(id);
    if (!earlier) { say(`${result.label}: new, ${result.coverage.status}`); continue; }
    if (earlier.coverage.status !== result.coverage.status) say(`${result.label}: ${earlier.coverage.status} → ${result.coverage.status}`);
    if (!statedBefore) continue;
    const a = new Set(statedBefore.results[id] ?? []), b = new Set(stated?.results[id] ?? []);
    const gone = [...a].filter(entry => !b.has(entry)), added = [...b].filter(entry => !a.has(entry));
    if (gone.length || added.length) say(`${result.label}: ${[...gone.map(entry => `- ${entry}`), ...added.map(entry => `+ ${entry}`)].join(', ')}`);
  }
}
console.log(`${changes} changes`);
