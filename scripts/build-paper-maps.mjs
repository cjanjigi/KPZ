import { mkdir, readFile, writeFile } from 'node:fs/promises';

const docs = new URL('../docs/', import.meta.url);
// Everything that belongs to this repository and not to the method is in docs/repository.json.
const { snapshot, repository: repo, site, papers } = JSON.parse(await readFile(new URL('repository.json', docs), 'utf8'));

function linksIn(text) {
  return [...text.matchAll(/\[([^\[\]]+)\]\(([^)]+)\)/g)].flatMap(([, label, destination]) => {
    const isRelativeLeanFile = /^\.\.\/\.\.\/.+\.lean(?:#L\d+(?:-L\d+)?)?$/.test(destination);
    const url = isRelativeLeanFile ? new URL(destination, `${repo}/blob/main/docs/coverage/`).href : destination;
    if (!url.startsWith(`${repo}/blob/main/`) && !url.startsWith(`${repo}/tree/main/`)) return [];
    return [{ label: label.replaceAll('`', ''), url }];
  });
}
const plain = text => text.replaceAll(/\[([^\[\]]+)\]\([^)]+\)/g, '').replaceAll('<br>', ' ')
  .replaceAll('&#124;', '|').replaceAll(/`|\*\*/g, '').replace(/\s+([.,])/g, '$1').trim();

const statusLabels = {
  certified: 'Formalized',
  restricted: 'Restricted',
  supporting: 'Supporting Lean',
  unfinished: 'Unfinished',
  not_assessed: 'Not assessed',
  not_in_release: 'Not in this snapshot',
};
const statusKeys = new Map(Object.entries(statusLabels).map(([key, label]) => [label, key]));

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

const tableText = value => value.replaceAll('|', '&#124;').replaceAll('\n', ' ');
const diagramText = value => value.replaceAll('"', '&quot;');

function staticMap(data, guide, coverage) {
  const { slug, title, clusters, edges, results } = data;
  const groupIndex = new Map(clusters.flatMap((group, index) => group.members.map(id => [id, index])));
  const resultIndex = new Map(results.map(result => [result.id, result]));
  const sectionArrows = new Set(edges.map(({ from, to }) => {
    const source = groupIndex.get(from);
    const target = groupIndex.get(to);
    return source === target ? null : `S${source} --> S${target}`;
  }).filter(Boolean));
  const resultLink = id => `[${resultIndex.get(id).label}](#result-${id})`;
  const lines = [
    `# Dependence map for ${title}`, '',
    `[Paper summary](../../${guide}) · [Coverage table](../../${coverage}) · [Coverage labels](../../status.md#reading-the-coverage-labels) · **[Interactive graph and Lean guide](${site}?paper=${slug})**`, '',
    'An arrow means that a result in the first section is used in the second. The result lists give the selected source dependencies behind the diagram.', '',
    '```mermaid', 'flowchart LR',
    ...clusters.map((group, index) => `    S${index}["${diagramText(group.title)}"]`),
    ...[...sectionArrows].map(arrow => `    ${arrow}`),
    '```', '',
  ];
  for (const group of clusters) {
    lines.push('## ' + group.title, '',
      '| Result | Lean coverage | Uses |',
      '| --- | --- | --- |');
    for (const id of group.members) {
      const result = resultIndex.get(id);
      const { label, title, coverage } = result;
      const parents = edges.filter(edge => edge.to === id).map(edge => resultLink(edge.from));
      const links = coverage.links.map(({ label, url }) => `[${tableText(label)}](${url})`);
      const resultCell = `${label} · ${title}`;
      const scope = coverage.scope.replace(/^(?:Formalized|Restricted|Partial|Supporting Lean|Not assessed|Unfinished|Not in this snapshot)\.\s*/, '');
      const statusCell = [`**${statusLabels[coverage.status]}**`, ...(scope ? [tableText(scope)] : []), ...links].join('<br>');
      lines.push(`| <a name="result-${id}"></a>${tableText(resultCell)} | ${statusCell} | ${parents.join(', ') || '—'} |`);
    }
    lines.push('');
  }
  return lines.join('\n');
}

async function writeMap(relativePath, content) {
  const output = new URL(relativePath, docs);
  if (process.argv.includes('--check')) {
    if (await readFile(output, 'utf8') !== content) throw new Error(`Regenerate ${relativePath}`);
  } else {
    await mkdir(new URL('./', output), { recursive: true });
    await writeFile(output, content);
  }
}

for (const [slug, config] of Object.entries(papers)) {
  const coverage = `coverage/${slug}.md`;
  const guide = config.guide.replace(/^docs\//, '');
  const source = await readFile(new URL(coverage, docs), 'utf8');
  const clusters = new Map();
  const results = [];
  const aliases = new Map();
  const seenIds = new Set();
  const columns = config.columns.slice(1);
  for (const row of source.split('\n').filter(line => /^\| .+ \|$/.test(line) && !/^\| (?:Source|Paper|---)/.test(line))) {
    const cells = row.slice(2, -2).split(' | ');
    const [label, title, ...remaining] = cells;
    if (remaining.length !== columns.length || !title?.trim()) throw new Error(`${slug}: missing title or wrong table width in ${row}`);
    const { topic = '', scope, links = '' } = Object.fromEntries(columns.map((key, index) => [key, remaining[index]]));
    const number = label.match(/(?:[A-Z]|\d+)\.\d+/)?.[0] || '';
    const group = number.split('.')[0] || (config.groupBySection && label.match(/^§(\d+)/)?.[1]) || 'other';
    const id = label.toLowerCase().replaceAll(/[^a-z0-9.]+/g, '-').replace(/^-+|-+$/g, '');
    if (!id || seenIds.has(id)) throw new Error(`${slug}: duplicate label ${label}`);
    seenIds.add(id);
    aliases.set(label, id);
    if (number && !aliases.has(number)) aliases.set(number, id);
    const description = plain(topic);
    const result = {
      id, label, title,
      ...(description && description !== '—' && description !== title ? { summary: description } : {}),
      coverage: parseCoverage(slug, label, scope, links),
    };
    if (!clusters.has(group)) {
      const title = /^\d+$/.test(group) ? config.sections[Number(group) - 1] : null;
      clusters.set(group, { id: `section-${group}`, title: title || (/^[A-Z]$/.test(group) ? `Appendix ${group}` : 'Further results'), members: [] });
    }
    clusters.get(group).members.push(id);
    results.push(result);
  }
  if (!results.length) throw new Error(`${slug}: no results found`);
  const edges = [];
  for (const [target, parents] of Object.entries(config.dependencies)) {
    for (const input of Array.isArray(parents) ? parents : parents.split(' ')) {
      const from = aliases.get(input), to = aliases.get(target);
      if (!from || !to || from === to) throw new Error(`${slug}: invalid dependency ${input} → ${target}`);
      edges.push({ from, to, evidence: `${target}, proof` });
    }
  }
  const data = {
    slug, title: config.title, authors: config.authors,
    notes: [`Lean snapshot ${snapshot.slice(0, 7)}. The graph shows selected proof dependencies. The linked coverage table records the scope of each result.`, ...(config.version ? [`Numbering follows the ${config.version}.`] : [])],
    guide: `${repo}/blob/main/docs/${guide}`, coverage: `${repo}/blob/main/docs/${coverage}`,
    clusters: [...clusters.values()], results, edges,
  };
  const output = `graphs/paper-results/${slug}`;
  await writeMap(`${output}.json`, JSON.stringify(data, null, 2) + '\n');
  await writeMap(`${output}.md`, staticMap(data, guide, coverage));
  console.log(`${slug}: ${results.length} results, ${edges.length} dependencies`);
}
