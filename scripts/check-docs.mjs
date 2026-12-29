/* Check the links of the Markdown files, and lead readers to the Lean guide.

     node scripts/check-docs.mjs           report problems
     node scripts/check-docs.mjs --write   correct the ones that have one correction

   1. Every relative link leads to a file, and to a heading or a line that exists.
   2. Every address of the site names a paper, a result and a statement that exist.
   3. A link to a Lean theorem that has a Lean guide leads to its page in the reader view, not to the
      source file. The coverage tables are the exception: their last column names the declarations from
      which the site is built, and the label of each row leads to its page.
   4. No two adjacent braces, which GitHub Pages reads as a command.

   Rule 3 needs docs/graphs/statements, so run build-statements.mjs before after a change of links. */

import { execFileSync } from 'node:child_process';
import { existsSync, readFileSync, readdirSync, statSync, writeFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { readerAddress } from './addresses.mjs';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const at = (...parts) => path.join(root, ...parts);
const readJson = file => JSON.parse(readFileSync(at(file), 'utf8'));
const write = process.argv.includes('--write');
const { repository, site, papers } = readJson('docs/repository.json');
const problems = [];
let corrected = 0;

const git = (...args) => execFileSync('git', args, { cwd: root, encoding: 'utf8' }).split('\n').filter(Boolean);
const documents = [...new Set([...git('ls-files', '*.md'), ...git('ls-files', '--others', '--exclude-standard', '*.md')])].filter(file => existsSync(at(file)) && !file.includes('node_modules'));

/* ---------- What the site can show ---------- */

/** For each paper its results: id → names of the Lean statements. And for each Lean file its statements. */
const pages = new Map(), statements = new Map();
for (const slug of Object.keys(papers)) {
  const map = `docs/graphs/paper-results/${slug}.json`, data = `docs/graphs/statements/${slug}.json`;
  if (!existsSync(at(map))) continue;
  const labels = new Map(readJson(map).results.map(({ id, label }) => [id, label]));
  const { results, declarations } = existsSync(at(data)) ? readJson(data) : { results: {}, declarations: {} };
  pages.set(slug, new Map([...labels.keys()].map(id => [id, results[id] ?? []])));
  for (const [id, names] of Object.entries(results)) for (const name of names) {
    const { module, lines } = declarations[name], file = `${module.replaceAll('.', '/')}.lean`;
    if (!statements.has(file)) statements.set(file, []);
    statements.get(file).push({ slug, id, name, lines, label: labels.get(id), only: names.length === 1 });
  }
}

/** The page for a link to a Lean file, if the link means a theorem that the site shows. A theorem can belong
    to several results: the paper and the number named near the link decide. */
function pageOf(file, line, text, context, paper) {
  const all = statements.get(file) ?? [];
  const names = new Set(all.map(entry => entry.name));
  const meant = line ? all.filter(({ lines }) => lines && lines[0] <= line && line <= lines[1]) : names.size === 1 && wholeFileIsStatement(file) ? all : [];
  if (!meant.length) return null;
  const number = entry => entry.label.match(/(?:[A-Z]|\d+)\.\d+/)?.[0];
  const own = meant.filter(entry => entry.slug === paper);
  const named = (entries, where) => entries.find(entry => number(entry) && new RegExp(`(^|[^\\d.])${number(entry).replace('.', '\\.')}($|[^\\d.]|\\.($|\\D))`).test(where));
  const { slug, id, name, only } = named(own, text) ?? named(meant, text) ?? named(own, context) ?? own[0] ?? meant[0];
  return readerAddress(site, slug, id, only ? undefined : name);
}
const wholeFileIsStatement = file => existsSync(at(file)) && (readFileSync(at(file), 'utf8').match(/^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public)\s+)*(?:theorem|lemma|def|abbrev|structure|class|inductive)\s/gm) ?? []).length === 1;

/* ---------- Links ---------- */

const headings = new Map();
function anchorsOf(file) {
  if (!headings.has(file)) {
    const seen = new Map(), text = readFileSync(at(file), 'utf8').replace(/^```[\s\S]*?^```/gm, '');
    headings.set(file, new Set([...text.matchAll(/^#+ (.+)$/gm)].map(([, title]) => {
      const base = title.replace(/\[([^\]]+)\]\([^)]+\)/g, '$1').toLowerCase().replace(/[^\p{L}\p{N}\s_-]/gu, '').trim().replace(/\s/g, '-');
      const count = seen.get(base) ?? 0; seen.set(base, count + 1);
      return count ? `${base}-${count}` : base;
    })));
  }
  return headings.get(file);
}

function checkFile(document, target, hash) {
  if (!existsSync(at(target))) return `${target} does not exist`;
  if (!hash) return null;
  const line = hash.match(/^L(\d+)(?:-L\d+)?$/)?.[1];
  if (line) return statSync(at(target)).isFile() && Number(line) <= readFileSync(at(target), 'utf8').split('\n').length ? null : `${target} has no line ${line}`;
  return target.endsWith('.md') && !anchorsOf(target).has(decodeURIComponent(hash)) ? `${target} has no heading #${hash}` : null;
}

function checkAddress(url) {
  const slug = url.searchParams.get('paper'), id = url.searchParams.get('result'), statement = url.searchParams.get('statement');
  if (!slug) return null;
  if (!papers[slug]) return `there is no paper ${slug}`;
  if (!id || !pages.has(slug)) return null;
  if (!pages.get(slug).has(id)) return `${slug} has no result ${id}`;
  return statement && !pages.get(slug).get(id).includes(statement) ? `${slug}, ${id} has no statement ${statement}` : null;
}

for (const document of documents) {
  const source = readFileSync(at(document), 'utf8');
  const slug = document.match(/^docs\/coverage\/(.+)\.md$/)?.[1];
  // Code is left alone. Formulas contain brackets, but no links to files.
  const parts = source.split(/(^```[\s\S]*?^```|`[^`\n]*`(?!\]))/gm);
  const say = (text, link) => problems.push(`${document}: ${text}${link ? `, in ${link}` : ''}`);
  let text = parts.map((part, index) => index % 2 ? part : part.replace(/\[((?:`[^`]*`|[^\[\]`])+)\]\(([^)\s]+)\)/g, (link, label, target, offset, whole) => {
    const published = target.startsWith(`${repository}/blob/main/`) || target.startsWith(`${repository}/tree/main/`);
    if (target.startsWith(site)) { const problem = checkAddress(new URL(target)); if (problem) say(problem, link); return link; }
    if (/^[a-z]+:/.test(target) && !published || !/[./#]/.test(target)) return link;   // the second case is a formula
    const [name, hash] = (published ? target.replace(/^https:\/\/github\.com\/[^/]+\/[^/]+\/(?:blob|tree)\/main\//, '') : target).split('#');
    const file = published ? name : name ? path.posix.normalize(path.posix.join(path.posix.dirname(document), name)) : document;
    const problem = checkFile(document, file, hash);
    if (problem) { say(problem, link); return link; }
    if (slug || !file.endsWith('.lean')) return link;
    const line = Number(hash?.match(/^L(\d+)/)?.[1]) || null, start = whole.lastIndexOf('\n', offset);
    const context = whole.slice(start, offset);
    const paper = document.match(/^docs\/guides\/(.+)\.md$/)?.[1] ?? [...context.matchAll(/[?&]paper=([a-z0-9-]+)/g)].at(-1)?.[1];
    const page = pageOf(file, line, label, context, paper);
    if (!page) return link;
    if (write) { corrected++; return `[${label}](${page})`; }
    say(`a Lean guide exists: ${page}`, link);
    return link;
  })).join('');
  if (slug && papers[slug]) text = text.split('\n').map(row => {
    if (!/^\| .+ \|$/.test(row) || /^\| (?:Source|Paper|---)/.test(row)) return row;
    const [first, ...cells] = row.slice(2, -2).split(' | '), label = first.match(/^\[(.+)\]\([^)]+\)$/)?.[1] ?? first;
    const id = label.toLowerCase().replaceAll(/[^a-z0-9.]+/g, '-').replace(/^-+|-+$/g, '');
    const wanted = /\]\([^)]*(?:\.lean|\/tree\/main\/)/.test(cells.join(' ')) ? `[${label}](${readerAddress(site, slug, id)})` : label;
    if (first === wanted) return row;
    if (!write) { say(`the label ${label} must be ${wanted}`); return row; }
    corrected++; return `| ${[wanted, ...cells].join(' | ')} |`;
  }).join('\n');
  if (/\{\{|\{%/.test(text)) say('two adjacent braces. Write { { with a space');
  if (write && text !== source) writeFileSync(at(document), text);
}

if (corrected) console.log(`${corrected} links corrected. Run the script again after the other scripts.`);
if (problems.length) { console.error(problems.join('\n')); console.error(`${problems.length} problems`); process.exit(1); }
console.log(`${documents.length} Markdown files checked.`);
