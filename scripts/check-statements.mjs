/* Check the data of the statement view without running Lean.

   1. Every link leads to a recorded definition, and every definition shows its body.
   2. Where the source names a structure by hand, as in `Measurable[m] f` or `@Continuous _ _ t t' f`,
      the exported text shows it. Lean's printer leaves such arguments out, and with them part of the
      mathematical content, so scripts/export-statements.lean adds them back.
   3. Every parameter marked in the text of a definition is one of its recorded parameters.
   4. Every linked declaration and every definition below it has a reading guide, and every coverage link
      to a Lean file leads to one declaration. */

import { readFileSync, readdirSync } from 'node:fs';

const at = file => new URL(`../${file}`, import.meta.url);
const readJson = file => JSON.parse(readFileSync(at(file), 'utf8'));
const problems = [];

const library = new Map();
for (const file of readdirSync(at('docs/graphs/library'))) {
  for (const [name, record] of Object.entries(readJson(`docs/graphs/library/${file}`))) library.set(name, record);
}

const pieces = record => [record.sig, record.body, ...(record.eqs ?? []), ...(record.fields ?? []).map(field => field.type), ...(record.ctors ?? []).map(constructor => constructor.sig)].filter(Boolean);
const chosen = piece => typeof piece === 'string' ? 0 : (piece[0] === -2 ? 1 : 0) + (piece[0] === -3 ? [] : piece.slice(1)).reduce((sum, inner) => sum + chosen(inner), 0);

const marked = piece => typeof piece === 'string' ? [] : piece[0] === -3 ? [piece[1]] : piece.slice(1).flatMap(marked);

function checkRecord(record, lookup) {
  for (const index of pieces(record).flatMap(marked)) if (!record.params?.[index]) problems.push(`${record.name} marks a parameter that is not recorded`);
  for (const link of record.links) {
    if (!link) continue;
    if (link.a) uses++;
    for (const name of [link.c, link.m, ...(link.i ?? []).flatMap(([, ...names]) => names)]) {
      if (name && !lookup(name)) problems.push(`${record.name} links to ${name}, which is not recorded`);
    }
  }
  if (['definition', 'abbreviation', 'instance'].includes(record.kind) && !record.body && !record.eqs) problems.push(`${record.name} has no body`);
}

let uses = 0;
const sources = new Map();
/** The statement or definition in the source, without comments and without the proof of a theorem. */
function sourceText(record) {
  const file = `${record.module.replaceAll('.', '/')}.lean`;
  if (!sources.has(file)) sources.set(file, readFileSync(at(file), 'utf8').split('\n'));
  const text = sources.get(file).slice(record.lines[0] - 1, record.lines[1]).join('\n')
    .replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '').replace(/^\s*@\[[^\]]*\]/, '');
  return record.kind === 'theorem' ? text.split(/:=\s*(?:by\b|\n|[A-Z@])/)[0] : text;
}
const byHand = /\b(?:Measurable|StronglyMeasurable|AEStronglyMeasurable|MeasurableSet|Continuous|IsOpen|IsClosed)\[|@(?:[A-Za-z]\w*\.)*(?:Measurable|StronglyMeasurable|Continuous|MeasurableSet|IsOpen|MeasurePreserving|IsStronglyMixing|Tendsto|nhds)\b/;

/** The name of the only structure of its type, as `m` in `[m : MeasurableSpace Ω]`, adds no information. */
function withoutOnlyStructures(record) {
  let text = sourceText(record);
  for (const { n, t, k } of record.params ?? []) if (k === 'c' && n && record.params.filter(other => other.t === t).length === 1) text = text.replaceAll(`[${n}]`, '');
  return text;
}

let statements = 0, compared = 0;
for (const file of readdirSync(at('docs/graphs/statements'))) {
  const data = readJson(`docs/graphs/statements/${file}`);
  const lookup = name => data.declarations[name] ?? library.get(name);
  for (const record of Object.values(data.declarations)) {
    checkRecord(record, lookup);
    if (record.lines && !['field', 'constructor', 'recursor'].includes(record.kind) && byHand.test(withoutOnlyStructures(record))) {
      compared++;
      if (!pieces(record).some(chosen)) problems.push(`${record.name}: the source names a structure by hand and the exported text does not show it`);
    }
  }
  statements += Object.keys(data.theorems).length;
  for (const [name, entry] of Object.entries(data.theorems)) {
    const { guide, kind } = data.declarations[name];
    if (!guide || kind === 'theorem' && (!guide.conclusion || !guide.objects)) problems.push(`${name} has no reading guide`);
    for (const other of entry.definitions) if (!data.declarations[other]?.guide) problems.push(`${other}, used by ${name}, has no guide`);
  }
  for (const id of Object.keys(data.files)) problems.push(`${file}: ${id} links to a whole file (${data.files[id].join(', ')}). Link to the declaration.`);
}
for (const record of library.values()) checkRecord(record, name => library.get(name));

if (problems.length) { console.error(problems.slice(0, 20).join('\n')); console.error(`${problems.length} problems`); process.exit(1); }
console.log(`${statements} statements and ${library.size} library definitions checked. ${compared} declarations name a structure by hand, and all of them show it. ${uses} uses of definitions record their arguments.`);
