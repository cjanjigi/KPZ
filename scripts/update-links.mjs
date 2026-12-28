/* Keep the links to Lean declarations correct when Lean files change.

     node scripts/update-links.mjs REF           show what would change
     node scripts/update-links.mjs REF --write   change the links

   REF is a Git revision in which the links were correct, for example origin/main. For every link
   `File.lean#L120` in README.md and in the Markdown files of docs/, the script finds the declaration at
   that line in REF and the line of the same declaration in the present file. It reports links whose
   declaration or file no longer exists. These need a decision by hand. Generated files are not changed:
   run the other scripts afterwards. */

import { execFileSync } from 'node:child_process';
import { existsSync, readFileSync, writeFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const reference = process.argv[2], write = process.argv.includes('--write');
if (!reference || reference.startsWith('--')) throw new Error('Usage: node scripts/update-links.mjs REF [--write]');
const git = (...args) => execFileSync('git', args, { cwd: root, encoding: 'utf8', maxBuffer: 1 << 28, stdio: ['ignore', 'pipe', 'ignore'] });

const declared = /^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public|nonrec|unsafe|partial)\s+)*(?:theorem|lemma|def|abbrev|structure|class(?:\s+inductive)?|inductive|instance)\s+([^\s:({\[]+)/;
/** The declarations of a Lean source: full name, first line of the docstring or attribute, line of the name. */
function declarationsIn(text) {
  const namespaces = [], found = [];
  let start = null, inComment = false;
  text.split('\n').forEach((line, index) => {
    const number = index + 1;
    if (inComment) { if (line.includes('-/')) inComment = false; return; }
    if (/^\/-/.test(line)) { if (line.startsWith('/--')) start ??= number; if (!line.includes('-/')) inComment = true; return; }
    const opened = line.match(/^namespace (\S+)/), closed = line.match(/^end (\S+)/), name = line.match(declared)?.[1];
    if (opened) namespaces.push(opened[1]);
    else if (closed && namespaces.at(-1) === closed[1]) namespaces.pop();
    if (name) { found.push({ name: [...namespaces, name].join('.'), start: start ?? number, line: number }); start = null; }
    else if (/^@\[/.test(line)) start ??= number;
    else if (line.trim() && !/^(?:open|include|omit|set_option|variable)\b.* in$/.test(line)) start = null;
  });
  return found;
}
/** The declaration that a link to a line means. */
const atLine = (declarations, line) => declarations.find(entry => entry.start <= line && line <= entry.line)
  ?? declarations.find(entry => line <= entry.line && entry.line <= line + 3)
  ?? declarations.findLast(entry => entry.line <= line);

const before = new Map(), after = new Map();
const old = file => { if (!before.has(file)) { let text = null; try { text = git('show', `${reference}:${file}`); } catch { /* new file */ } before.set(file, text && declarationsIn(text)); } return before.get(file); };
const current = file => { if (!after.has(file)) after.set(file, existsSync(path.join(root, file)) ? declarationsIn(readFileSync(path.join(root, file), 'utf8')) : null); return after.get(file); };

const documents = git('ls-files', 'README.md', 'docs/*.md').trim().split('\n').filter(file => !file.startsWith('docs/graphs/paper-results/'));
let links = 0, moved = 0;
const lost = [];
for (const document of documents) {
  const text = readFileSync(path.join(root, document), 'utf8');
  const changed = text.replace(/\]\(([^)\s]+?\.lean)#L(\d+)(-L\d+)?\)/g, (link, target, line, end) => {
    const remote = target.match(/^https:\/\/github\.com\/[^/]+\/[^/]+\/blob\/main\/(.+)$/);
    if (/^https?:/.test(target) && !remote) return link;   // a fixed revision or another repository
    const file = remote ? remote[1] : path.posix.normalize(path.posix.join(path.posix.dirname(document), target));
    links++;
    const meant = old(file) && atLine(old(file), Number(line));
    if (!meant) { if (!current(file)) lost.push(`${document}: ${file} does not exist`); return link; }
    if (!current(file)) { lost.push(`${document}: ${file} was removed (${meant.name})`); return link; }
    const now = current(file).find(entry => entry.name === meant.name);
    if (!now) { lost.push(`${document}: ${meant.name} is no longer in ${file}`); return link; }
    const place = now.line + Number(line) - meant.line, corrected = Math.max(1, place);
    if (corrected === Number(line)) return link;
    moved++;
    return `](${target}#L${corrected}${end ? `-L${Number(end.slice(2)) + corrected - Number(line)}` : ''})`;
  });
  if (write && changed !== text) writeFileSync(path.join(root, document), changed);
}
console.log(`${links} links to lines of Lean files. ${moved} ${write ? 'corrected' : 'need a new line'}, ${lost.length} without a declaration.`);
if (lost.length) { console.log(lost.join('\n')); process.exitCode = 1; }
