/* What is missing for the reading guides, for those who write the Lean files.

     node scripts/reading-gaps.mjs            a summary for every paper
     node scripts/reading-gaps.mjs PAPER      the list for one paper, in Markdown

   A definition needs a Name, a Meaning and a Notation (or Reads, if it is a statement). The guides work
   without them: the wording then uses the Lean name. Definitions used by many statements come first. */

import { existsSync, readFileSync, readdirSync } from 'node:fs';

const at = file => new URL(`../${file}`, import.meta.url);
const readJson = file => JSON.parse(readFileSync(at(file), 'utf8'));
const read = slug => ({ data: readJson(`docs/graphs/statements/${slug}.json`), map: readJson(`docs/graphs/paper-results/${slug}.json`) });

function gapsOf({ data, map }) {
  const uses = new Map();
  for (const entry of Object.values(data.theorems)) for (const name of entry.definitions) uses.set(name, (uses.get(name) ?? 0) + 1);
  const definitions = [...uses].map(([name, count]) => {
    const record = data.declarations[name], has = new Set(record.metadata ?? []);
    const isStatement = Boolean(record.guide?.says), type = ['structure', 'class', 'inductive', 'instance'].includes(record.kind);
    const missing = [!has.has('name') && 'Name', !has.has('meaning') && !record.doc && !record.internalLabels && 'Meaning', !type && !has.has('notation') && !has.has('reads') && (isStatement ? 'Reads' : 'Notation')].filter(Boolean);
    return { name, count, missing, record };
  }).filter(entry => entry.missing.length).sort((a, b) => b.count - a.count || a.name.localeCompare(b.name));
  const labels = new Map(map.results.map(result => [result.id, result.label]));
  const linked = map.results.filter(result => result.coverage.links.length);
  return {
    definitions, total: uses.size, results: linked.length,
    files: Object.entries(data.files).map(([id, files]) => ({ label: labels.get(id), files })),
    // Labels of LaTeX sources and codes of private lists mean nothing to a reader.
    internal: Object.values(data.declarations).filter(record => record.guide && record.internalLabels).map(record => record.name),
    undescribed: Object.keys(data.theorems).filter(name => !data.theorems[name].statement && !data.declarations[name].doc && !data.declarations[name].internalLabels),
  };
}

const slugs = readdirSync(at('docs/graphs/statements')).map(file => file.replace('.json', ''));
const chosen = process.argv[2];
if (!chosen) {
  console.log('| Paper | Results with Lean | Definitions | Without full metadata | Theorems without a docstring | Docstrings with internal labels | Links to a whole file |\n| --- | --- | --- | --- | --- | --- | --- |');
  for (const slug of slugs) {
    const gaps = gapsOf(read(slug));
    console.log(`| ${slug} | ${gaps.results} | ${gaps.total} | ${gaps.definitions.length} | ${gaps.undescribed.length} | ${gaps.internal.length} | ${gaps.files.length} |`);
  }
} else {
  if (!existsSync(at(`docs/graphs/statements/${chosen}.json`))) throw new Error(`Unknown paper ${chosen}. Known: ${slugs.join(', ')}`);
  const paper = read(chosen), gaps = gapsOf(paper);
  console.log(`# Missing metadata: ${paper.map.title}\n`);
  if (gaps.files.length) console.log(`## Coverage links to a whole file\n\nLink to the declaration that states the result.\n\n${gaps.files.map(({ label, files }) => `- ${label}: ${files.join(', ')}`).join('\n')}\n`);
  console.log(`## Definitions\n\nThe number says how many linked statements use the definition.\n`);
  for (const { name, count, missing, record } of gaps.definitions) {
    const args = (record.params ?? []).filter(parameter => !parameter.k && !parameter.p).map((parameter, index) => `\`{${parameter.n ?? index + 1}}\``);
    console.log(`- ${count} · \`${name}\` (${record.module.replaceAll('.', '/')}.lean${record.lines ? `#L${record.lines[0]}` : ''}). Missing: ${missing.join(', ')}.${args.length ? ` Arguments: ${args.join(' ')}` : ''}`);
  }
  if (gaps.undescribed.length) console.log(`\n## Theorems without a docstring\n\n${gaps.undescribed.map(name => `- \`${name}\``).join('\n')}`);
  if (gaps.internal.length) console.log(`\n## Docstrings with internal labels\n\nThe reading guides leave out the sentences with labels of a LaTeX source, line numbers and references to private lists. Use the number in the paper in their place.\n\n${gaps.internal.map(name => `- \`${name}\``).join('\n')}`);
}
