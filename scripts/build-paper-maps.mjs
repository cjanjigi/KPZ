/* Build the data of the interactive graph from the Markdown sources.

   Inputs
   - docs/repository.json      name and address of the repository, papers, sections, dependencies
   - docs/guides/PAPER.md      introduction to a paper: every section "## …" is shown on its page
   - docs/coverage/PAPER.md    one row for each numbered result

   Outputs
   - docs/graphs/papers.json               the list of papers with the number of results of each status
   - docs/graphs/paper-results/PAPER.json  introduction, results, coverage and arrows of one paper

   Usage: node scripts/build-paper-maps.mjs [--check]
   With --check the files are compared with the ones in the repository. */

import { existsSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { readerAddress } from './addresses.mjs';

const docs = new URL('../docs/', import.meta.url);
const read = file => readFileSync(new URL(file, docs), 'utf8');
const { snapshot, repository: repo, site, papers } = JSON.parse(read('repository.json'));

const statusLabels = {
  certified: 'Formalized',
  restricted: 'Restricted',
  supporting: 'Supporting Lean',
  unfinished: 'Unfinished',
  not_assessed: 'Not assessed',
  not_in_release: 'Not in this snapshot',
};
const statusKeys = new Map(Object.entries(statusLabels).map(([key, label]) => [label, key]));

/* ---------- Text ---------- */

function linksIn(text) {
  return [...text.matchAll(/\[([^\[\]]+)\]\(([^)]+)\)/g)].flatMap(([, label, destination]) => {
    const isRelativeLeanFile = /^\.\.\/\.\.\/.+\.lean(?:#L\d+(?:-L\d+)?)?$/.test(destination);
    const url = isRelativeLeanFile ? new URL(destination, `${repo}/blob/main/docs/coverage/`).href : destination;
    if (!url.startsWith(`${repo}/blob/main/`) && !url.startsWith(`${repo}/tree/main/`)) return [];
    return [{ label: label.replaceAll('`', ''), url }];
  });
}
/** Text of a cell. Links to Lean are listed below it on the site, so only the words of other links stay. */
const plain = text => text.replaceAll(/\[([^\[\]]+)\]\([^)]+\.lean[^)]*\)/g, '').replaceAll(/\[([^\[\]]+)\]\([^)]+\)/g, '$1').replaceAll('<br>', ' ')
  .replaceAll('&#124;', '|').replaceAll(/`|\*\*/g, '').replace(/\s+([.,])/g, '$1').trim();

/** The sections of an introduction. Relative links become addresses, since the site has another folder. */
function introduction(slug, file) {
  const base = `${repo}/blob/main/docs/${file}`;
  const sections = read(file).split(/^## /m).slice(1).map(section => {
    const end = section.indexOf('\n');
    const text = section.slice(end).trim()
      .replace(/^```math\n([\s\S]*?)\n```$/gm, (_, formula) => `$$${formula}$$`)
      .replace(/\]\((?!https?:)([^)\s]+)\)/g, (_, target) => `](${new URL(target, base).href})`);
    return { title: section.slice(0, end).trim(), text };
  });
  if (!sections.length) throw new Error(`docs/${file} has no section`);
  return sections;
}

/* ---------- Coverage ---------- */

function parseCoverage(slug, label, cell, links) {
  const prefix = cell.match(/^\*\*([^*]+)\.\*\*\s+/);
  const status = statusKeys.get(prefix?.[1]);
  if (!status) throw new Error(`${slug}: the scope of ${label} must begin with a coverage label in bold, followed by a sentence`);
  const scope = cell.slice(prefix[0].length);
  const leanLinks = linksIn(`${scope} ${links}`);
  if (['certified', 'restricted', 'supporting'].includes(status) && leanLinks.length === 0) {
    throw new Error(`${slug}: ${label} is ${prefix[1]} but has no Lean declaration link`);
  }
  return { status, scope: plain(scope).replace(/(?:\s*·\s*)+$/, '').trim(), links: leanLinks };
}

/** The rows of a coverage table. The label of a formalized result links to its page. */
function parseTable(slug, config) {
  const clusters = new Map(), results = [], aliases = new Map(), seen = new Set();
  const columns = config.columns.slice(1);
  for (const row of read(`coverage/${slug}.md`).split('\n').filter(line => /^\| .+ \|$/.test(line) && !/^\| (?:Source|Paper|---)/.test(line))) {
    const [first, title, ...remaining] = row.slice(2, -2).split(' | ');
    if (remaining.length !== columns.length || !title?.trim()) throw new Error(`${slug}: missing title or wrong table width in ${row}`);
    const linked = first.match(/^\[(.+)\]\(([^)]+)\)$/), label = linked?.[1] ?? first;
    const { topic = '', scope, links = '' } = Object.fromEntries(columns.map((key, index) => [key, remaining[index]]));
    const number = label.match(/(?:[A-Z]|\d+)\.\d+/)?.[0] || '';
    const group = number.split('.')[0] || (config.groupBySection && label.match(/^§(\d+)/)?.[1]) || 'other';
    const id = label.toLowerCase().replaceAll(/[^a-z0-9.]+/g, '-').replace(/^-+|-+$/g, '');
    if (!id || seen.has(id)) throw new Error(`${slug}: duplicate label ${label}`);
    seen.add(id);
    aliases.set(label, id);
    if (number && !aliases.has(number)) aliases.set(number, id);
    const description = plain(topic), coverage = parseCoverage(slug, label, scope, links);
    const address = readerAddress(site, slug, id);
    if (coverage.links.length && linked?.[2] !== address) throw new Error(`docs/coverage/${slug}.md: ${label} must link to ${address}. Run node scripts/check-docs.mjs --write.`);
    results.push({ id, label, title, ...(description && description !== '—' && description !== title ? { summary: description } : {}), coverage });
    if (!clusters.has(group)) {
      const heading = /^\d+$/.test(group) ? config.sections[Number(group) - 1] : null;
      clusters.set(group, { id: `section-${group}`, title: heading ? `${group}. ${heading}` : /^[A-Z]$/.test(group) ? `Appendix ${group}` : 'Further results', members: [] });
    }
    clusters.get(group).members.push(id);
  }
  if (!results.length) throw new Error(`${slug}: no results found`);
  return { clusters: [...clusters.values()], results, aliases };
}

function parseArrows(slug, dependencies, aliases) {
  return Object.entries(dependencies).flatMap(([target, sources]) => (Array.isArray(sources) ? sources : sources.split(' ')).map(source => {
    const from = aliases.get(source), to = aliases.get(target);
    if (!from || !to || from === to) throw new Error(`${slug}: invalid dependency ${source} → ${target}`);
    return { from, to };
  }));
}

/* ---------- Output ---------- */

const files = new Map(), list = [];
for (const [slug, config] of Object.entries(papers)) {
  const { clusters, results, aliases } = parseTable(slug, config);
  const edges = parseArrows(slug, config.dependencies, aliases);
  const counts = {};
  for (const { coverage } of results) counts[coverage.status] = (counts[coverage.status] ?? 0) + 1;
  list.push({ slug, title: config.title, authors: config.authors, counts });
  files.set(`paper-results/${slug}.json`, {
    slug, title: config.title, authors: config.authors,
    introduction: introduction(slug, config.guide.replace(/^docs\//, '')),
    notes: [...(config.version ? [`Numbering follows the ${config.version}.`] : []), `Lean snapshot ${snapshot.slice(0, 7)}. The graph shows selected dependencies between the printed proofs.`],
    coverage: `${repo}/blob/main/docs/coverage/${slug}.md`,
    clusters, results, edges,
  });
  console.log(`${slug}: ${results.length} results, ${edges.length} dependencies`);
}
files.set('papers.json', list);

const folder = new URL('graphs/paper-results/', docs);
const present = existsSync(folder) ? readdirSync(folder).map(file => `paper-results/${file}`) : [];
if (process.argv.includes('--check')) {
  const stale = [...new Set([...files.keys(), ...present])].filter(file => !files.has(file) || !existsSync(new URL(`graphs/${file}`, docs)) || read(`graphs/${file}`) !== `${JSON.stringify(files.get(file), null, 2)}\n`);
  if (stale.length) throw new Error(`Run scripts/build-paper-maps.mjs. Out of date: ${stale.join(', ')}`);
} else {
  mkdirSync(folder, { recursive: true });
  for (const file of present) if (!files.has(file)) rmSync(new URL(`graphs/${file}`, docs));
  for (const [file, data] of files) writeFileSync(new URL(`graphs/${file}`, docs), `${JSON.stringify(data, null, 2)}\n`);
}
