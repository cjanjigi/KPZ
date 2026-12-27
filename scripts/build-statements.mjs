/* Build the data behind the "Statement" part of the paper maps.

   Inputs
   - docs/statements/PAPER.md              plain-text statements, one section per Lean theorem
   - docs/statements/PAPER-definitions.md  plain-text meanings, one section per Lean definition
   - docs/graphs/paper-results/PAPER.json  results and their Lean links (build-paper-maps.mjs)
   - the compiled Lean library, read by scripts/export-statements.lean

   Outputs
   - docs/graphs/statements/PAPER.json     statements and the project definitions they use
   - docs/graphs/library/NN.json           Mathlib and core Lean definitions, shared by all papers

   Usage
     node scripts/build-statements.mjs                 build the linked modules first with `lake build`
     node scripts/build-statements.mjs --export FILE   reuse an earlier export
     node scripts/build-statements.mjs --check         compare with the files in the repository */

import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const at = (...parts) => path.join(root, ...parts);
const readJson = file => JSON.parse(readFileSync(file, 'utf8'));
const libraryShards = 64;

/* ---------- Plain-text statements ---------- */

/** Sections `## \`Lean.name\`` whose fields start with a bold label such as `**Title.**`. */
function parseSections(file, fields) {
  const sections = new Map();
  for (const block of readFileSync(file, 'utf8').split(/^## /m).slice(1)) {
    if (block.startsWith('Arguments\n')) continue;
    const name = block.match(/^`([^`]+)`/)?.[1];
    if (!name) throw new Error(`${file}: a section has no Lean name: ${block.slice(0, 60)}`);
    if (sections.has(name)) throw new Error(`${file}: two sections for ${name}`);
    const entry = {};
    const parts = block.split(/^\*\*([A-Z][A-Za-z ]+)\.\*\*[ \t]*/m);
    for (let i = 1; i < parts.length; i += 2) entry[parts[i].toLowerCase()] = parts[i + 1].trim();
    for (const field of fields) if (!entry[field]) throw new Error(`${file}: ${name} has no field "${field}"`);
    sections.set(name, entry);
  }
  return sections;
}

/** Lines "- `key`: text" as a map. */
const argumentLines = text => new Map([...(text ?? '').matchAll(/^- `([^`]+)`: (.+)$/gm)].map(match => [match[1], match[2].trim()]));

/** The arguments that have the same role in every definition of a paper, listed as "- `name : type`: text". */
const commonArguments = file => argumentLines(readFileSync(file, 'utf8').split(/^## /m).find(block => block.startsWith('Arguments\n')));

/** Words for the arguments that a user of the definition writes, by position. A definition can describe an
    argument itself, by its name or, if it has none, by its place among the written arguments. */
function describeArguments(record, own, common) {
  const words = {}, used = new Set();
  let place = 0;
  (record.params ?? []).forEach((parameter, index) => {
    if (parameter.k) return;
    place++;
    const key = parameter.n ?? String(place);
    if (own.has(key)) used.add(key);
    const text = own.get(key) ?? common.get(`${parameter.n} : ${parameter.t}`);
    if (text) words[index] = text;
    else if (!parameter.p) throw new Error(`${record.name}: the argument ${key} : ${parameter.t} is not described`);
  });
  for (const key of own.keys()) if (!used.has(key)) throw new Error(`${record.name} has no argument ${key}`);
  return words;
}

/** Labels such as "Theorem 2.13" in a "Paper" field. Text after "Compare" is only a pointer. */
function resultLabels(text) {
  return [...text.split(/\bCompare\b/)[0].matchAll(/\b(Theorem|Lemma|Proposition|Corollary|Remark) ([A-Z]\.\d+|\d+\.\d+)/g)]
    .map(match => `${match[1]} ${match[2]}`);
}

/* ---------- Lean links of the paper maps ---------- */

const declaration = /^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public|nonrec)\s+)*(?:theorem|lemma|def|abbrev|structure|class|inductive)\s+([^\s:({\[]+)/;
const sourceDeclarations = new Map();
function declarationsIn(file) {
  if (!sourceDeclarations.has(file)) {
    const namespaces = [], found = [];
    readFileSync(at(file), 'utf8').split('\n').forEach((line, index) => {
      const opened = line.match(/^namespace (\S+)/), closed = line.match(/^end (\S+)/), declared = line.match(declaration);
      if (opened) namespaces.push(opened[1]);
      else if (closed && namespaces.at(-1) === closed[1]) namespaces.pop();
      else if (declared) found.push({ line: index + 1, name: [...namespaces, declared[1]].join('.') });
    });
    sourceDeclarations.set(file, found);
  }
  return sourceDeclarations.get(file);
}

/** The declaration behind a coverage link: the one at its line, the one it names, or the only one. */
function linkedDeclaration({ label, url }) {
  const match = url.match(/\/blob\/main\/(.+\.lean)(?:#L(\d+))?/);
  if (!match) return null;
  const [, file, line] = match;
  const found = declarationsIn(file);
  const target = line
    ? found.find(d => d.line >= Number(line) && d.line <= Number(line) + 3) ?? found.findLast(d => d.line <= Number(line))
    : found.find(d => d.name === label || d.name.endsWith(`.${label}`)) ?? (found.length === 1 ? found[0] : null);
  if (!target) throw new Error(`No declaration found for the link "${label}" to ${url}`);
  return { name: target.name, module: file.replace(/\.lean$/, '').replaceAll('/', '.') };
}

/** Everything a paper needs from Lean: result → declarations, and the modules to import. */
function readPaper(slug) {
  const theorems = parseSections(at('docs/statements', `${slug}.md`), ['paper', 'title', 'statement']);
  const meanings = parseSections(at('docs/statements', `${slug}-definitions.md`), ['name', 'meaning']);
  const common = commonArguments(at('docs/statements', `${slug}-definitions.md`));
  const map = readJson(at('docs/graphs/paper-results', `${slug}.json`));
  const modules = new Set(), results = {};
  const byLabel = new Map(map.results.map(result => [result.label, result.id]));
  for (const result of map.results) {
    results[result.id] = [];
    for (const link of result.coverage.links) {
      const target = linkedDeclaration(link);
      if (!target) continue;
      modules.add(target.module);
      if (!results[result.id].includes(target.name)) results[result.id].push(target.name);
    }
  }
  const unnumbered = [];
  for (const [name, entry] of theorems) {
    const ids = resultLabels(entry.paper).map(label => byLabel.get(label)).filter(Boolean);
    if (!ids.length) unnumbered.push(name);
    for (const id of ids) results[id] = [name, ...results[id].filter(other => other !== name)];
  }
  // Statements with a plain-text version come first, in the order of the statements file.
  const order = new Map([...theorems.keys()].map((name, index) => [name, index]));
  for (const id of Object.keys(results)) {
    results[id].sort((a, b) => (order.get(a) ?? Infinity) - (order.get(b) ?? Infinity) || 0);
    if (!results[id].length) delete results[id];
  }
  return { slug, theorems, meanings, common, modules, results, unnumbered };
}

/* ---------- Lean export ---------- */

function exportFromLean(papers) {
  const folder = mkdtempSync(path.join(tmpdir(), 'kpz-statements-'));
  try {
    const roots = path.join(folder, 'roots.txt'), output = path.join(folder, 'export.jsonl');
    const names = new Set(papers.flatMap(paper => [...paper.theorems.keys(), ...Object.values(paper.results).flat()]));
    const modules = new Set(papers.flatMap(paper => [...paper.modules]));
    writeFileSync(roots, [...names].join('\n') + '\n');
    const run = spawnSync('lake', ['env', 'lean', '--run', at('scripts/export-statements.lean'), roots, output, ...modules],
      { cwd: root, stdio: ['ignore', 'inherit', 'inherit'] });
    if (run.status !== 0) throw new Error('The Lean export failed. Build the linked modules with `lake build` first.');
    return readFileSync(output, 'utf8');
  } finally { rmSync(folder, { recursive: true, force: true }); }
}

/* ---------- Output ---------- */

const allowedAxioms = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const projectLibraries = new Set(readFileSync(at('lakefile.lean'), 'utf8').match(/(?<=lean_lib «)[^»]+/g));
const isProject = record => projectLibraries.has(record.module?.split('.')[0]);

/** FNV-1a hash. docs/assets/statement-view.js uses the same function to find a definition. */
function shardOf(name) {
  let hash = 0x811c9dc5;
  for (const byte of new TextEncoder().encode(name)) hash = Math.imul(hash ^ byte, 0x01000193) >>> 0;
  return hash % libraryShards;
}

const proofName = /[^\s()⟨⟩,]*\._proof_\d+[✝¹²³⁴⁵⁶⁷⁸⁹⁰]*/g;
/** Long arguments are functions or sets that the reader sees in full in the text itself. */
const shortened = text => text.length > 240 ? `${text.slice(0, 239)}…` : text;
const argumentText = argument => argument === 0 ? 0 : shortened(argument.replaceAll(proofName, '⋯'));

/** Private names carry a dagger and side conditions proved by a tactic have generated names. */
function tidy(piece, links) {
  if (typeof piece === 'string') return piece.replaceAll(proofName, '⋯');
  if (piece[0] === -3) return [-3, piece[1], tidy(piece[2], links)];
  const [link, ...pieces] = piece;
  return [link, ...pieces.map(inner => {
    const text = tidy(inner, links);
    return links[link] && typeof text === 'string' ? text.replace(/✝$/, '') : text;
  })];
}

function loadRecords(text) {
  const records = new Map(text.trim().split('\n').map(line => JSON.parse(line)).map(record => [record.name, record]));
  for (const record of records.values()) {
    // Keep only links that lead somewhere.
    record.links = record.links.map(link => {
      if (!records.has(link.c)) return 0;
      const kept = { c: link.c };
      if (link.a) kept.a = link.a.map(argumentText);
      if (link.m && records.has(link.m)) { kept.m = link.m; if (link.ma?.length) kept.ma = link.ma.map(argumentText); }
      const structures = (link.i ?? []).map(([type, ...names]) => [type, ...names.filter(name => records.has(name))]).filter(entry => entry.length > 1);
      if (structures.length) kept.i = structures;
      return kept;
    });
    for (const key of ['sig', 'body']) if (record[key]) record[key] = tidy(record[key], record.links);
    if (record.eqs) record.eqs = record.eqs.map(piece => tidy(piece, record.links));
    for (const field of record.fields ?? []) field.type = tidy(field.type, record.links);
    for (const constructor of record.ctors ?? []) constructor.sig = tidy(constructor.sig, record.links);
    for (const axiom of record.axioms ?? []) {
      if (!allowedAxioms.has(axiom)) throw new Error(`${record.name} depends on the axiom ${axiom}`);
    }
  }
  return records;
}

/** Definitions reached from `name`, each after the definitions it uses. */
function dependencyOrder(records, name) {
  const seen = new Set(), ordered = [];
  const stack = [{ name, next: 0 }];
  seen.add(name);
  while (stack.length) {
    const top = stack.at(-1), uses = records.get(top.name).uses;
    if (top.next < uses.length) {
      const next = uses[top.next++];
      if (!seen.has(next) && records.has(next)) { seen.add(next); stack.push({ name: next, next: 0 }); }
    } else { ordered.push(top.name); stack.pop(); }
  }
  return ordered.slice(0, -1);
}

/** Constructors, fields and compiler-generated helpers are explained by the type or definition around them. */
const isHelper = record => ['constructor', 'field', 'recursor'].includes(record.kind) || /\.(match_\d+|_|proof_)/.test(record.name) || record.name.includes('._@.');

function paperData(paper, records) {
  const theorems = {}, declarations = {};
  const names = new Set([...paper.theorems.keys(), ...Object.values(paper.results).flat()]);
  const add = name => {
    const record = records.get(name);
    if (!isProject(record) || declarations[name]) return;
    const { uses, ...kept } = record;
    declarations[name] = kept;
  };
  for (const name of names) {
    if (!records.has(name)) throw new Error(`The Lean export does not contain ${name}`);
    const all = dependencyOrder(records, name);
    const own = all.filter(other => isProject(records.get(other)));
    add(name); own.forEach(add);
    const reading = own.filter(other => !isHelper(records.get(other)));
    theorems[name] = {
      ...paper.theorems.get(name),
      definitions: reading,
      count: [reading.length, all.filter(other => !isProject(records.get(other)) && !isHelper(records.get(other))).length],
    };
  }
  const meanings = {};
  for (const [name, { arguments: own, ...entry }] of paper.meanings) {
    if (!declarations[name]) continue;
    const words = describeArguments(records.get(name), argumentLines(own), paper.common);
    meanings[name] = Object.keys(words).length ? { ...entry, arguments: words } : entry;
  }
  return { slug: paper.slug, results: paper.results, unnumbered: paper.unnumbered, theorems, meanings, declarations };
}

function sourceLocations() {
  const packages = Object.fromEntries(readJson(at('lake-manifest.json')).packages.map(entry => [entry.name, entry.rev]));
  const toolchain = readFileSync(at('lean-toolchain'), 'utf8').trim().split(':').at(-1);
  const core = `https://github.com/leanprover/lean4/blob/${toolchain}/src/`;
  return {
    Mathlib: `https://github.com/leanprover-community/mathlib4/blob/${packages.mathlib}/`,
    Batteries: `https://github.com/leanprover-community/batteries/blob/${packages.batteries}/`,
    Init: core, Std: core, Lean: core,
    project: 'https://github.com/cjanjigi/KPZ/blob/main/',
  };
}

/** Write the generated files, or with --check compare them with the ones in the repository. */
function save(files) {
  const folders = ['docs/graphs/statements', 'docs/graphs/library'];
  if (process.argv.includes('--check')) {
    const present = folders.flatMap(folder => existsSync(at(folder)) ? readdirSync(at(folder)).map(file => `${folder}/${file}`) : []);
    const stale = [...new Set([...files.keys(), ...present])].filter(file => !files.has(file) || !existsSync(at(file)) || readFileSync(at(file), 'utf8') !== files.get(file));
    if (stale.length) throw new Error(`Run scripts/build-statements.mjs. Out of date: ${stale.slice(0, 5).join(', ')}`);
    return;
  }
  for (const folder of folders) {
    if (existsSync(at(folder))) rmSync(at(folder), { recursive: true });
    mkdirSync(at(folder), { recursive: true });
  }
  for (const [file, content] of files) writeFileSync(at(file), content);
}

function main() {
  const slugs = readdirSync(at('docs/statements')).filter(file => file.endsWith('-definitions.md')).map(file => file.replace('-definitions.md', ''));
  const papers = slugs.map(readPaper);
  const given = process.argv.indexOf('--export');
  const records = loadRecords(given > 0 ? readFileSync(process.argv[given + 1], 'utf8') : exportFromLean(papers));
  const files = new Map();
  const sources = sourceLocations();
  for (const paper of papers) {
    const data = { sources, libraryShards, ...paperData(paper, records) };
    files.set(`docs/graphs/statements/${paper.slug}.json`, JSON.stringify(data) + '\n');
    const missing = Object.keys(data.declarations).filter(name => data.theorems[name]?.statement === undefined && !data.meanings[name] && !isHelper(records.get(name)));
    console.log(`${paper.slug}: ${paper.theorems.size} plain-text statements, ${Object.keys(data.theorems).length} Lean statements, ${Object.keys(data.meanings).length} definitions explained, ${missing.length} declarations without plain text`);
  }
  const shards = Array.from({ length: libraryShards }, () => ({}));
  let count = 0;
  for (const { uses, ...record } of records.values()) {
    if (isProject(record)) continue;
    shards[shardOf(record.name)][record.name] = record;
    count++;
  }
  shards.forEach((shard, index) => files.set(`docs/graphs/library/${String(index).padStart(2, '0')}.json`, JSON.stringify(shard) + '\n'));
  save(files);
  console.log(`library: ${count} definitions in ${libraryShards} files`);
}

main();
