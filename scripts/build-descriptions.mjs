/* Describe the Lean formalization of each paper, from the generated data and the coverage tables.

   Inputs
   - docs/repository.json                   title, authors, reference
   - docs/graphs/paper-results/PAPER.json   results with their coverage (build-paper-maps.mjs)
   - docs/graphs/statements/PAPER.json      statements and definitions (build-statements.mjs)
   - docs/errata.md                         only whether it has a section with the title of the paper

   Outputs
   - docs/guides/PAPER.md                   the description, for readers of the repository
   - docs/graphs/descriptions/PAPER.json    the same sections, shown when the paper is opened on the site

   Nothing in the descriptions is written by hand: they count, list and quote.

   Usage: node scripts/build-descriptions.mjs [--check]
   With --check the files are compared with the ones in the repository. */

import { existsSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { paperAddress, readerAddress } from './addresses.mjs';

const docs = new URL('../docs/', import.meta.url);
const read = file => readFileSync(new URL(file, docs), 'utf8');
const { repository: repo, site, papers } = JSON.parse(read('repository.json'));

/** The definitions listed are the ones in the largest number of statements. */
const definitionsShown = 8;

/** Labels whose results are listed, in this order. Formalized results are only counted. */
const exceptions = [
  ['restricted', 'Restricted'], ['supporting', 'Supporting Lean'], ['unfinished', 'Unfinished'],
  ['not_in_release', 'Not in this snapshot'], ['not_assessed', 'Not assessed'],
];

/* ---------- Text ---------- */

const joined = items => items.length < 2 ? items.join('') : `${items.slice(0, -1).join(', ')} and ${items.at(-1)}`;
const counted = (number, one, many = `${one}s`) => `${number} ${number === 1 ? one : many}`;
/** Up to the first full stop outside a formula that is followed by a space. A number of the paper in front is left out. */
function firstSentence(text) {
  const line = text.replace(/\s+/g, ' ').trim().replace(/^[A-Z][a-z]+ [\dA-Z][\d.()]*\. (?=\S)/, '');
  let formula = false, code = false;
  for (let index = 0; index < line.length; index++) {
    if (line[index] === '$') formula = !formula;
    if (line[index] === '`') code = !code;
    if (line[index] === '.' && !formula && !code && /^( [A-Z$`]|$)/.test(line.slice(index + 1)) && !/\b(?:e\.g|i\.e|cf|resp)$/.test(line.slice(0, index))) return line.slice(0, index + 1);
  }
  return line;
}

/* ---------- Sections ---------- */

function resultSection(slug, { results, title }) {
  const having = status => results.filter(result => result.coverage.status === status);
  const label = result => result.coverage.links.length ? `[${result.label}](${readerAddress(site, slug, result.id)})` : result.label;
  const lines = [`The coverage table has ${counted(results.length, 'entry', 'entries')}, one for each numbered result or topic of the paper.`, '',
    ...(having('certified').length ? [`- **Formalized:** ${having('certified').length}.`] : [])];
  for (const [status, words] of exceptions) {
    const found = having(status);
    if (found.length) lines.push(`- **${words}:** ${found.length}. ${found.map(label).join(', ')}.`);
  }
  if (existsSync(new URL('errata.md', docs)) && read('errata.md').split('\n').some(line => /^#+ /.test(line) && line.replace(/^#+ /, '').replaceAll("'", '’') === title.replaceAll("'", '’'))) {
    lines.push('', `Where a printed statement needs a correction, Lean proves the corrected one. The corrections are in the [errata](${repo}/blob/main/docs/errata.md).`);
  }
  return { title: 'Results', text: lines.join('\n') };
}

function statementSection({ theorems, declarations }) {
  const names = Object.keys(theorems), libraries = new Map();
  for (const name of names) { const library = declarations[name].module.split('.')[0]; libraries.set(library, (libraries.get(library) ?? 0) + 1); }
  const proved = names.filter(name => declarations[name].kind === 'theorem').length, defined = names.length - proved;
  const kinds = joined([...(proved ? [counted(proved, 'theorem')] : []), ...(defined ? [counted(defined, 'definition')] : [])]);
  const places = joined([...libraries].sort((a, b) => b[1] - a[1]).map(([library, number]) => libraries.size > 1 ? `\`${library}\` (${number})` : `\`${library}\``));
  return { title: 'Lean statements', text: `The entries refer to ${kinds}, from the ${libraries.size > 1 ? 'libraries' : 'library'} ${places}.` };
}

/** Definitions by the number of statements in which they occur. Copies with the same name are counted together.
    Only definitions explained for readers are listed: those with metadata, and those in a module `….Reading.…`. */
function definitionSection(slug, { results, theorems, declarations, meanings }) {
  const found = new Map();
  for (const name of Object.keys(theorems)) {
    const seen = new Set();
    for (const { c: used } of declarations[name].links ?? []) {
      const record = declarations[used];
      if (used === name || !record || !['definition', 'abbreviation', 'structure', 'inductive'].includes(record.kind)) continue;
      const about = meanings[used], text = about?.meaning ?? (record.module.split('.').includes('Reading') ? record.doc : null);
      if (!text) continue;
      const key = about?.name ?? firstSentence(text);
      if (seen.has(key)) continue;
      seen.add(key);
      const entry = found.get(key) ?? { title: about?.name, text: firstSentence(text), number: 0, lean: new Map() };
      entry.number++; entry.lean.set(used, (entry.lean.get(used) ?? 0) + 1);
      found.set(key, entry);
    }
  }
  const listed = [...found.values()].sort((a, b) => b.number - a.number).slice(0, definitionsShown);
  if (!listed.length) return null;
  const lines = listed.map(({ title, text, number, lean }) => {
    const [name] = [...lean].sort((a, b) => b[1] - a[1])[0], record = declarations[name];
    // A definition that is itself an entry of the coverage table has a Lean guide.
    const entry = Object.keys(results).find(id => results[id].includes(name));
    const link = `[\`${name}\`](${entry ? readerAddress(site, slug, entry, name) : `${repo}/blob/main/${record.module.replaceAll('.', '/')}.lean#L${record.lines[0]}`})`;
    return `- ${title ? `**${title[0].toUpperCase()}${title.slice(1)}.** ` : ''}${text} ${link}, in ${counted(number, 'statement')}.`;
  });
  return { title: 'Definitions in the statements', text: `The definitions of this repository that occur in the largest number of the statements above:\n\n${lines.join('\n')}` };
}

function conventionSection({ theorems, declarations, conventions }) {
  const numbers = new Map();
  for (const [name, { definitions }] of Object.entries(theorems)) {
    const ids = new Set([name, ...definitions].flatMap(other => (declarations[other].guide?.conventions ?? []).map(({ id }) => id)));
    for (const id of ids) numbers.set(id, (numbers.get(id) ?? 0) + 1);
  }
  if (!numbers.size) return null;
  const list = [...numbers].sort((a, b) => b[1] - a[1]).map(([id, number]) => `${conventions[id].title[0].toLowerCase()}${conventions[id].title.slice(1)} (${number})`);
  return { title: 'Conventions of Lean', text: `Lean gives a value to every expression, also where the mathematical expression has none. The conventions that occur in the statements or in the definitions behind them, with the number of statements: ${list.join('; ')}. The Lean guide of each statement explains them and gives the places.` };
}

/* ---------- Output ---------- */

const files = new Map();
for (const [slug, { title, authors, reference }] of Object.entries(papers)) {
  const results = JSON.parse(read(`graphs/paper-results/${slug}.json`)), statements = JSON.parse(read(`graphs/statements/${slug}.json`));
  const sections = [resultSection(slug, results), statementSection(statements), definitionSection(slug, statements), conventionSection(statements)].filter(Boolean);
  files.set(`graphs/descriptions/${slug}.json`, `${JSON.stringify(sections, null, 2)}\n`);
  files.set(`guides/${slug}.md`, `${[
    `# ${title}: the Lean formalization`,
    [`${joined(authors)}.`, reference].filter(Boolean).join(' '),
    `**[Read the Lean statements in the interactive graph and Lean guide](${paperAddress(site, slug)})**, where this description is shown as well. The file is generated by \`scripts/build-descriptions.mjs\`.`,
    ...sections.map(section => `## ${section.title}\n\n${section.text}`),
  ].join('\n\n')}\n`);
}

const folders = ['graphs/descriptions', 'guides'];
const present = folders.flatMap(folder => existsSync(new URL(folder, docs)) ? readdirSync(new URL(folder, docs)).map(file => `${folder}/${file}`) : []);
if (process.argv.includes('--check')) {
  const stale = [...new Set([...files.keys(), ...present])].filter(file => !files.has(file) || !existsSync(new URL(file, docs)) || read(file) !== files.get(file));
  if (stale.length) throw new Error(`Run scripts/build-descriptions.mjs. Out of date: ${stale.join(', ')}`);
} else {
  for (const folder of folders) mkdirSync(new URL(`${folder}/`, docs), { recursive: true });
  for (const file of present) if (!files.has(file)) rmSync(new URL(file, docs));
  for (const [file, content] of files) writeFileSync(new URL(file, docs), content);
}
console.log(`${papers ? Object.keys(papers).length : 0} descriptions`);
