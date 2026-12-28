/* Open every result of the maps in a browser and look for errors.

     node scripts/check-pages.mjs [--paper PAPER] [--width 390] [--every N] [--port N]

   For each result the script opens all statements and guides and three definitions of each guide. It
   reports errors of the page, formulas that MathJax cannot read, text that contains unprocessed TeX,
   and pages that are wider than the window. Run it at the default width of 1500 and at 390.

   Needs Playwright with Chromium: `npm install --no-save playwright && npx playwright install chromium`.
   Without a network, --cdn FOLDER takes Cytoscape and MathJax from a folder of npm packages, and the
   environment variable CHROMIUM names the browser to use. */

import { spawn } from 'node:child_process';
import { readFileSync, readdirSync } from 'node:fs';
import { createRequire } from 'node:module';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const option = (name, standard) => { const place = process.argv.indexOf(name); return place > 0 ? process.argv[place + 1] : standard; };
const width = Number(option('--width', 1500)), every = Number(option('--every', 1)), only = option('--paper'), cdn = option('--cdn');
const port = Number(option('--port', 4174));

const { chromium } = createRequire(path.join(process.cwd(), 'package.json'))('playwright');
const server = spawn(process.execPath, [path.join(root, 'scripts/serve-docs.mjs')], { env: { ...process.env, DOCS_PORT: String(port) }, stdio: ['ignore', 'pipe', 'inherit'] });
process.once('exit', () => server.kill());   // also after an unexpected error
await new Promise((resolve, reject) => { server.stdout.once('data', resolve); server.once('exit', () => reject(new Error('The local server did not start.'))); });

/** Runs in the page. */
async function inspect() {
  const wait = time => new Promise(resolve => setTimeout(resolve, time));
  document.querySelectorAll('.st-item').forEach(item => { item.open = true; });
  await wait(120);
  document.querySelectorAll('details.rg-holder').forEach(holder => { holder.open = true; });
  await wait(200);
  for (const guide of document.querySelectorAll('.rg-guide')) {
    const rows = [...guide.querySelectorAll('.st-definitions .st-row')];
    for (const row of new Set([rows[0], rows[rows.length >> 1], rows.at(-1)])) row?.click();
  }
  await wait(400);
  await window.MathJax?.typesetPromise?.();
  const text = nodes => [...nodes].map(node => node.textContent.trim().slice(0, 90));
  return {
    statements: document.querySelectorAll('.st-item').length,
    guides: document.querySelectorAll('.rg-guide').length,
    definitions: document.querySelectorAll('.st-card').length,
    problems: [
      ...text(document.querySelectorAll('.st-error')).map(entry => `error: ${entry}`),
      ...[...document.querySelectorAll('mjx-merror')].map(node => `formula: ${node.getAttribute('data-mjx-error')}`),
      ...text([...document.querySelectorAll('.rg-say, .rg-events p, .rg-conventions p, .rg-objects td')].filter(node => /\$|undefined/.test(node.textContent))).map(entry => `unprocessed: ${entry}`),
      ...(document.documentElement.scrollWidth > innerWidth ? [`wider than the window by ${document.documentElement.scrollWidth - innerWidth}`] : []),
    ],
  };
}

let failed = 0;
try {
  const browser = await chromium.launch(process.env.CHROMIUM ? { executablePath: process.env.CHROMIUM } : {});
  const page = await browser.newPage({ viewport: { width, height: 1000 } });
  const errors = [];
  page.on('pageerror', error => errors.push(`page: ${error.message}`));
  if (cdn) await page.route('https://cdn.jsdelivr.net/npm/**', route => {
    const file = new URL(route.request().url()).pathname.replace('/npm/', '').replace(/@[\d.]+/, '');
    route.fulfill({ body: readFileSync(path.join(cdn, file)), contentType: 'text/javascript' });
  });
  const total = { results: 0, statements: 0, guides: 0, definitions: 0 };
  let index = 0;
  for (const file of readdirSync(path.join(root, 'docs/graphs/statements'))) {
    const slug = file.replace('.json', '');
    if (only && only !== slug) continue;
    for (const id of Object.keys(JSON.parse(readFileSync(path.join(root, 'docs/graphs/statements', file), 'utf8')).results)) {
      if (index++ % every) continue;
      const view = total.results % 2 ? '&view=reading' : '';
      await page.goto(`http://127.0.0.1:${port}/paper-map.html?paper=${slug}&result=${encodeURIComponent(id)}${view}`);
      let found;
      try { await page.waitForSelector('.st-item', { timeout: 15000 }); found = await page.evaluate(inspect); }
      catch (error) { found = { statements: 0, guides: 0, definitions: 0, problems: [error.message.split('\n')[0]] }; }
      const problems = [...found.problems, ...errors.splice(0), ...(found.guides === found.statements ? [] : ['a statement has no guide'])];
      total.results++;
      for (const key of ['statements', 'guides', 'definitions']) total[key] += found[key];
      if (problems.length) { failed++; console.error(`${slug} ${id}\n  ${[...new Set(problems)].slice(0, 5).join('\n  ')}`); }
    }
  }
  await browser.close();
  console.log(`${total.results} results, ${total.statements} statements, ${total.guides} guides and ${total.definitions} definitions opened at width ${width}. ${failed} results with problems.`);
} finally { server.kill(); }
if (failed) process.exit(1);
