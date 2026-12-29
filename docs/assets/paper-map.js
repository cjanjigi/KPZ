/* The interactive graph and Lean guide.

   Three pages in one file: the list of papers, a paper (the description of its formalization beside the graph of its
   results), and a result (its statements beside the graph). In the reader view the graph becomes a
   narrow list, and the text has the rest of the window. The address holds the state:

     ?paper=PAPER                     the paper
     &result=ID                       a result
     &statement=LEAN.NAME             one of its Lean statements, opened and scrolled to
     &view=reading                    the reader view

   Data: repository.json, graphs/papers.json and graphs/paper-results/PAPER.json, which
   scripts/build-paper-maps.mjs writes. statement-view.js shows the Lean statements. */
'use strict';

const ui = Object.fromEntries(['brand', 'paper-select', 'problem', 'home', 'work', 'search', 'filters', 'focus', 'scroll', 'graph',
  'arrows', 'lines', 'sections', 'nothing', 'reader', 'previous', 'next', 'overview', 'to-list', 'reader-view', 'detail', 'map'].map(id => [id, document.getElementById(id)]));

const statuses = {
  certified: ['✓', 'Formalized'],
  restricted: ['◐', 'Restricted'],
  supporting: ['◇', 'Supporting Lean'],
  unfinished: ['⊘', 'Unfinished'],
  not_assessed: ['?', 'Not assessed'],
  not_in_release: ['○', 'Not in this snapshot'],
};
const narrow = matchMedia('(max-width: 900px)');

let repository, papers;
let paper = null;              // data of the open paper
let results = new Map();       // id → result
let uses = new Map(), usedBy = new Map();   // id → ids, from the arrows of the paper
let cards = new Map();         // id → button in the graph
let selected = null, hovered = null;
let onlyConnected = false, allArrows = false;
const shown = new Set();       // statuses chosen as a filter; none means all

function el(tag, className, ...content) {
  const node = document.createElement(tag);
  if (className) node.className = className;
  node.append(...content.filter(part => part !== undefined && part !== null));
  return node;
}
const kit = () => window.LeanStatements.kit;

/** The symbol of a status. The half circle is drawn, since few fonts have it at a readable size. */
function symbolOf(status) {
  const symbol = el('span', `symbol ${status}`, status === 'restricted' ? '' : statuses[status][0]);
  symbol.setAttribute('aria-hidden', 'true');
  return symbol;
}
const badge = status => el('span', `status ${status}`, symbolOf(status), ` ${statuses[status][1]}`);

/* ---------- Address ---------- */

const stateOf = url => ({ paper: url.searchParams.get('paper'), result: url.searchParams.get('result'), statement: url.searchParams.get('statement'), reading: url.searchParams.get('view') === 'reading' });

function addressOf({ paper: slug, result, statement, reading }) {
  const url = new URL(location.pathname, location.origin);
  if (slug) url.searchParams.set('paper', slug);
  if (result) url.searchParams.set('result', result);
  if (statement) url.searchParams.set('statement', statement);
  if (reading) url.searchParams.set('view', 'reading');
  return url;
}

/** Show a state. `history` is 'push' for a step of the reader, 'replace' for a change of the view. */
async function go(state, step = 'push') {
  const url = addressOf(state);
  if (step === 'push' && url.href !== location.href) try { history.pushState(null, '', url); } catch { /* an embedded page may not change its address */ }
  if (step === 'replace') try { history.replaceState(null, '', url); } catch { /* as above */ }
  await show(state);
}

async function show(state) {
  try {
    ui.problem.hidden = true;
    if (!state.paper || !papers.some(entry => entry.slug === state.paper)) { showHome(); return; }
    if (paper?.slug !== state.paper) await openPaper(state.paper);
    ui.home.hidden = true; ui.work.hidden = false;
    document.body.classList.add('app');
    setReader(state.reading);
    if (results.has(state.result)) await openResult(state.result, state.statement);
    else await openDescription(state.statement);
  } catch (error) {
    ui.problem.hidden = false; ui.problem.textContent = error.message;
  }
}

/* ---------- List of papers ---------- */

function showHome() {
  paper = null; selected = null;
  document.body.classList.remove('app');
  ui.work.hidden = true; ui.home.hidden = false;
  ui['paper-select'].value = '';
  document.title = `Interactive graph and Lean guide · ${repository.name}`;
  const list = el('ol', 'papers');
  for (const entry of papers) {
    const link = el('a', '', entry.title); link.href = addressOf({ paper: entry.slug });
    const bar = el('div', 'bar-of-results'); bar.setAttribute('aria-hidden', 'true');
    const counts = Object.keys(statuses).filter(status => entry.counts[status]);
    for (const status of counts) { const part = el('span', status); part.style.flexGrow = entry.counts[status]; bar.append(part); }
    list.append(el('li', '', el('h2', '', link), el('p', 'authors', entry.authors.join(', ')), bar,
      el('p', 'counts', counts.map(status => `${entry.counts[status]} ${statuses[status][1].replace(/^./, first => first.toLowerCase())}`).join(' · '))));
  }
  ui.home.replaceChildren(
    el('h1', '', 'Interactive graph and Lean guide'),
    el('p', 'lead', 'Choose a paper to see its results and how they depend on each other. Every result with a Lean statement can be read here: its objects, hypotheses and conclusion in words next to the Lean text, and every definition below it, down to Mathlib and core Lean.'),
    list);
  scrollTo(0, 0);
}

/* ---------- A paper ---------- */

async function openPaper(slug) {
  const read = async folder => {
    const response = await fetch(`graphs/${folder}/${encodeURIComponent(slug)}.json`);
    if (!response.ok) throw new Error('The data of this paper could not be loaded.');
    return response.json();
  };
  const [data, description] = await Promise.all([read('paper-results'), read('descriptions')]);
  paper = { ...data, description, slug };
  results = new Map(paper.results.map(result => [result.id, result]));
  uses = new Map(paper.results.map(({ id }) => [id, []])); usedBy = new Map(paper.results.map(({ id }) => [id, []]));
  for (const { from, to } of paper.edges) { uses.get(to).push(from); usedBy.get(from).push(to); }
  selected = null; hovered = null; onlyConnected = false; shown.clear();
  ui['paper-select'].value = slug; ui.search.value = '';
  drawCards(); drawFilters();
  ui.scroll.scrollTop = 0;
}

function drawCards() {
  cards = new Map();
  ui.sections.replaceChildren(...paper.clusters.map(cluster => {
    const grid = el('div', 'cards');
    for (const id of cluster.members) {
      const result = results.get(id), mark = symbolOf(result.coverage.status);
      mark.title = statuses[result.coverage.status][1];
      const card = el('button', `card ${result.coverage.status}`, el('span', 'number', result.label), mark, el('span', 'title', result.title));
      card.type = 'button'; card.dataset.id = id;
      cards.set(id, card); grid.append(card);
    }
    return el('section', 'section', el('h3', '', cluster.title), grid);
  }));
}

function drawFilters() {
  const present = Object.keys(statuses).filter(status => paper.results.some(result => result.coverage.status === status));
  ui.filters.replaceChildren(...present.map(status => {
    const count = paper.results.filter(result => result.coverage.status === status).length;
    const button = el('button', `filter ${status}`, symbolOf(status), ` ${statuses[status][1]} `, el('b', '', String(count)));
    button.type = 'button'; button.setAttribute('aria-pressed', 'false');
    button.addEventListener('click', () => {
      if (shown.has(status)) shown.delete(status); else shown.add(status);
      button.setAttribute('aria-pressed', String(shown.has(status))); refresh();
    });
    return button;
  }));
}

/** All results that a result uses, also indirectly. */
function behind(id) {
  const found = new Set(), open = [id];
  while (open.length) for (const other of uses.get(open.pop())) if (!found.has(other)) { found.add(other); open.push(other); }
  return found;
}

/** Bring the graph up to date with the search, the filters and the selected result. */
function refresh() {
  const words = ui.search.value.trim().toLocaleLowerCase().split(/\s+/).filter(Boolean);
  const near = selected && onlyConnected ? new Set([selected, ...behind(selected), ...usedBy.get(selected)]) : null;
  let count = 0;
  for (const [id, card] of cards) {
    const { label, title, coverage } = results.get(id), text = `${label} ${title}`.toLocaleLowerCase();
    card.hidden = !(words.every(word => text.includes(word)) && (!shown.size || shown.has(coverage.status)) && (!near || near.has(id)));
    if (!card.hidden) count++;
  }
  ui.graph.classList.toggle('only-connected', Boolean(near));
  for (const section of ui.sections.children) section.hidden = !section.querySelector('.card:not([hidden])');
  ui.nothing.hidden = count > 0;
  mark();
}

/** Colour the neighbours of the result under the pointer, or else of the selected one, and draw the arrows. */
function mark() {
  const centre = hovered ?? selected;
  ui.graph.classList.toggle('has-centre', Boolean(centre));
  for (const [id, card] of cards) {
    card.classList.toggle('selected', id === selected);
    if (id === selected) card.setAttribute('aria-current', 'true'); else card.removeAttribute('aria-current');
    card.classList.toggle('centre', id === centre);
    card.classList.toggle('used', Boolean(centre) && uses.get(centre).includes(id));
    card.classList.toggle('user', Boolean(centre) && usedBy.get(centre).includes(id));
  }
  drawFocus(); drawArrows();
}

function drawFocus() {
  const centre = hovered ?? selected;
  if (!centre) {
    const button = el('button', 'link', allArrows ? 'Hide the arrows' : 'Show all arrows'); button.type = 'button';
    button.addEventListener('click', () => { allArrows = !allArrows; mark(); });
    ui.focus.replaceChildren('Point at a result to see what it uses and where it is used. Select it to read it.', button);
    return;
  }
  const line = [el('strong', '', results.get(centre).label), ' '];
  const before = uses.get(centre).length, after = usedBy.get(centre).length, further = behind(centre).size - before;
  if (before) line.push(el('span', 'key used', `uses ${before}${further ? `, and ${further} indirectly` : ''}`));
  if (after) line.push(el('span', 'key user', `is used by ${after}`));
  if (!before && !after) line.push('has no recorded dependencies.');
  if (selected && (uses.get(selected).length || usedBy.get(selected).length)) {
    const button = el('button', 'link', onlyConnected ? 'Show all results' : 'Show only its dependencies');
    button.type = 'button';
    button.addEventListener('click', () => { onlyConnected = !onlyConnected; refresh(); reveal(selected); });
    line.push(button);
  }
  ui.focus.replaceChildren(...line);
}

const inList = () => document.body.classList.contains('reader-view') || narrow.matches;

function drawArrows() {
  const lines = [];
  if (paper && !inList()) {
    const centre = hovered ?? selected, frame = ui.graph.getBoundingClientRect();
    ui.arrows.setAttribute('width', frame.width); ui.arrows.setAttribute('height', ui.graph.scrollHeight);
    const place = id => { const box = cards.get(id).getBoundingClientRect(); return { left: box.left - frame.left, top: box.top - frame.top, width: box.width, height: box.height }; };
    for (const { from, to } of paper.edges) {
      if (cards.get(from).hidden || cards.get(to).hidden) continue;
      const kind = to === centre ? 'used' : from === centre ? 'user' : '';
      if (!kind && !(centre ? onlyConnected && !hovered : allArrows)) continue;
      const path = document.createElementNS('http://www.w3.org/2000/svg', 'path');
      path.setAttribute('d', curve(place(from), place(to)));
      path.setAttribute('class', `line ${kind}`); path.setAttribute('marker-end', 'url(#head)');
      lines.push([kind ? 1 : 0, path]);
    }
  }
  ui.lines.replaceChildren(...lines.sort((a, b) => a[0] - b[0]).map(([, path]) => path));
}

/** A curve from the border of one card to the border of another. */
function curve(a, b) {
  const ax = a.left + a.width / 2, bx = b.left + b.width / 2, ay = a.top + a.height / 2, by = b.top + b.height / 2;
  if (Math.abs(ay - by) < a.height / 2) {      // the same row
    const right = bx > ax, x1 = right ? a.left + a.width : a.left, x2 = right ? b.left - 2 : b.left + b.width + 2;
    const far = Math.abs(x2 - x1) > 40;        // cards lie between: pass below them
    if (!far) return `M${x1} ${ay} L${x2} ${by}`;
    const y = a.top + a.height, z = b.top + b.height + 2;
    return `M${ax} ${y} C${ax} ${y + 26} ${bx} ${z + 26} ${bx} ${z}`;
  }
  const down = by > ay, y1 = down ? a.top + a.height : a.top, y2 = down ? b.top - 2 : b.top + b.height + 2;
  const bend = Math.max(22, Math.min(90, Math.abs(y2 - y1) / 2)) * (down ? 1 : -1);
  return `M${ax} ${y1} C${ax} ${y1 + bend} ${bx} ${y2 - bend} ${bx} ${y2}`;
}

/** Scroll the graph, and only the graph, until a card is visible. */
function reveal(id) {
  const card = cards.get(id);
  if (!card || card.hidden || narrow.matches) return;
  const box = card.getBoundingClientRect(), frame = ui.scroll.getBoundingClientRect();
  if (box.top < frame.top + 40 || box.bottom > frame.bottom - 20) ui.scroll.scrollTop += box.top - frame.top - frame.height / 3;
}

/* ---------- The text beside the graph ---------- */

function setReader(on) {
  document.body.classList.toggle('reader-view', on);
  ui['reader-view'].setAttribute('aria-pressed', String(on));
  ui['reader-view'].textContent = on ? 'Show the graph' : 'Reader view';
}

/** Address of a link inside the site, or null. The Markdown sources link to the published address. */
function inside(href) {
  const url = new URL(href, location.href);
  const site = new URL(repository.site);
  const here = url.origin === location.origin && url.pathname === location.pathname;
  const published = url.origin === site.origin && [site.pathname, `${site.pathname}index.html`, `${site.pathname}paper-map.html`].includes(url.pathname);
  return (here || published) && !url.hash ? stateOf(url) : null;
}

function neighbours(title, ids, kind) {
  if (!ids.length) return null;
  const list = el('p', `neighbours ${kind}`, el('span', '', title));
  for (const id of ids) {
    const { label, title: name } = results.get(id);
    const link = el('a', '', label); link.title = name;
    link.href = addressOf({ paper: paper.slug, result: id, reading: document.body.classList.contains('reader-view') });
    list.append(link);
  }
  return list;
}

/** Steps through the results in the order of the paper. */
function setSteps() {
  const order = paper.clusters.flatMap(cluster => cluster.members), place = selected ? order.indexOf(selected) : -1;
  for (const [button, id] of [[ui.previous, order[place - 1]], [ui.next, order[place + 1]]]) {
    button.hidden = !id; button.dataset.id = id ?? '';
    if (id) { button.querySelector('span').textContent = results.get(id).label; button.title = results.get(id).title; }
  }
  ui.overview.hidden = !selected;
}

function setDetail(...nodes) {
  window.MathJax?.typesetClear?.([ui.detail]);
  ui.detail.replaceChildren(...nodes.filter(Boolean));
  ui.reader.scrollTop = 0;
}

async function openDescription(statement) {
  selected = null; hovered = null; onlyConnected = false;
  refresh(); setSteps();
  document.title = `${paper.title} · Interactive graph and Lean guide · ${repository.name}`;
  const unnumbered = el('div', 'statements');
  // Titles of journals are in italics in Markdown, which the page does not need.
  const reference = repository.papers[paper.slug].reference?.replace(/(^|[^*])\*([^*]+)\*(?!\*)/g, '$1$2');
  setDetail(el('h1', '', paper.title), el('p', 'authors', paper.authors.join(', ')), reference && kit().prose(reference),
    ...paper.description.flatMap(({ title, text }) => [el('h2', '', title), kit().prose(text)]),
    unnumbered,
    el('p', 'small', ...paper.notes.flatMap(note => [note, ' ']), link('Coverage table', paper.coverage)));
  kit().typeset(ui.detail);
  await window.LeanStatements.renderUnnumbered(unnumbered, paper.slug);
  if (statement && !selected) openStatement(unnumbered, statement);
}

function link(text, href) { const node = el('a', '', text); node.href = href; node.target = '_blank'; node.rel = 'noopener noreferrer'; return node; }

/** A description that says more than the title. */
function addsToTitle(summary, title) {
  const words = text => new Set(text.toLowerCase().match(/[a-z]{4,}/g) ?? []);
  const known = [...words(title)].map(word => word.slice(0, 5)), said = [...words(summary)];
  return said.filter(word => !known.includes(word.slice(0, 5))).length > 2;
}

/** Open one statement of the panel and bring it into view. */
function openStatement(parent, name) {
  const items = [...parent.querySelectorAll('.st-item')], item = items.find(node => node.dataset.name === name);
  if (!item) return;
  for (const other of items) other.open = other === item;
  item.scrollIntoView({ block: 'start' });
}

async function openResult(id, statement) {
  const result = results.get(id);
  selected = id; hovered = null;
  if (cards.get(id).hidden) { ui.search.value = ''; shown.clear(); onlyConnected = false; drawFilters(); }
  refresh(); setSteps(); reveal(id);
  document.title = `${result.label} · ${paper.title} · ${repository.name}`;
  const statements = el('div', 'statements'), links = el('p', 'declarations');
  for (const { label, url } of result.coverage.links) links.append(link(label, url), ' ');
  const scope = el('div', `scope ${result.coverage.status}`, badge(result.coverage.status),
    el('p', '', result.coverage.scope || 'The correspondence with a Lean declaration has not been determined.'), links);
  setDetail(el('p', 'label', result.label), el('h1', '', result.title),
    result.summary && addsToTitle(result.summary, result.title) ? el('p', 'summary', result.summary) : null,
    neighbours('Uses', uses.get(id), 'used'), neighbours('Used by', usedBy.get(id), 'user'), scope, statements);
  kit().typeset(ui.detail);
  if (narrow.matches) ui.reader.scrollIntoView({ block: 'start' });
  // The statements link to the same declarations as the scope.
  if (await window.LeanStatements.render(statements, paper.slug, id)) links.remove();
  if (statement && selected === id) openStatement(statements, statement);
}

/* ---------- Events ---------- */

const reading = () => document.body.classList.contains('reader-view');
const open = id => go({ paper: paper.slug, result: id, reading: reading() });

ui.graph.addEventListener('click', event => {
  const card = event.target.closest('.card');
  if (card) open(card.dataset.id);
});
ui.graph.addEventListener('pointerover', event => {
  const id = event.pointerType === 'touch' ? null : event.target.closest('.card')?.dataset.id ?? null;
  if (id !== hovered) { hovered = id === selected ? null : id; mark(); }
});
ui.graph.addEventListener('pointerleave', () => { if (hovered) { hovered = null; mark(); } });
ui.graph.addEventListener('focusin', event => { const id = event.target.closest('.card')?.dataset.id; if (id && event.target.matches(':focus-visible')) { hovered = id === selected ? null : id; mark(); } });
ui.search.addEventListener('input', () => { hovered = null; refresh(); });
ui.search.addEventListener('keydown', event => {
  if (event.key === 'Escape') { ui.search.value = ''; refresh(); }
  if (event.key === 'Enter') { const first = [...cards].find(([, card]) => !card.hidden); if (first) open(first[0]); }
});
for (const button of [ui.previous, ui.next]) button.addEventListener('click', () => open(button.dataset.id));
ui.overview.addEventListener('click', () => go({ paper: paper.slug, reading: reading() }));
ui['to-list'].addEventListener('click', () => ui.map.scrollIntoView({ block: 'start' }));
ui['reader-view'].addEventListener('click', () => {
  setReader(!reading());
  try { history.replaceState(null, '', addressOf({ paper: paper.slug, result: selected, reading: reading() })); } catch { /* embedded page */ }
  mark(); if (selected) reveal(selected);
});
ui['paper-select'].addEventListener('change', () => go({ paper: ui['paper-select'].value, reading: reading() }));
document.addEventListener('click', event => {
  if (event.defaultPrevented || event.button || event.metaKey || event.ctrlKey || event.shiftKey) return;
  const anchor = event.target.closest('a[href]');
  if (!anchor || anchor.classList.contains('st-permanent')) return;
  const state = anchor === ui.brand ? {} : inside(anchor.href);
  if (!state) return;
  event.preventDefault(); go(state);
});
document.addEventListener('keydown', event => {
  if (event.key === '/' && !ui.work.hidden && !event.target.closest('input, textarea, select')) { event.preventDefault(); ui.search.focus(); }
});
addEventListener('popstate', () => show(stateOf(new URL(location.href))));
new ResizeObserver(() => { if (paper) drawArrows(); }).observe(ui.graph);

async function start() {
  const read = async file => { const response = await fetch(file); if (!response.ok) throw new Error(`${file} could not be loaded.`); return response.json(); };
  [repository, papers] = await Promise.all([read('repository.json'), read('graphs/papers.json')]);
  ui.brand.textContent = repository.name;
  document.querySelectorAll('[data-repository]').forEach(node => { node.href = repository.repository + node.dataset.repository; });
  ui['paper-select'].append(new Option('Choose a paper', ''), ...papers.map(({ slug, title }) => new Option(title, slug)));
  await show(stateOf(new URL(location.href)));
}
start().catch(error => { ui.problem.hidden = false; ui.problem.textContent = error.message; });
