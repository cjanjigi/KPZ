'use strict';

const ui = Object.fromEntries([
  'load-status', 'workspace', 'search-form', 'module-search', 'library-filter', 'match-count',
  'search-results', 'search-pages', 'selection-message', 'graph', 'edge-layer', 'edges',
  'selected-card', 'module-name', 'module-source', 'external-detail', 'external-heading',
  'external-imports', 'import-count', 'import-list', 'import-empty', 'import-pages',
  'importer-count', 'importer-list', 'importer-empty', 'importer-pages'
].map(id => [id, document.getElementById(id)]));

const searchPageSize = 12;
const neighborPageSize = 8;
const count = new Intl.NumberFormat();
const svg = 'http://www.w3.org/2000/svg';
const defaultModule = 'PathLaws.LastPassage.ContinuumLandscapeLawUniqueness';

let modules;
let sourceBase;
let externalModules;
let idsByName;
let selected;
let matches = [];
let searchPage = 0;
let importPage = 0;
let importerPage = 0;

function element(tag, text) {
  const node = document.createElement(tag);
  if (text !== undefined) node.textContent = text;
  return node;
}

function moduleUrl(name) {
  const url = new URL(location.href);
  url.searchParams.set('module', name);
  url.hash = '';
  return url;
}

function moduleLink(module) {
  const link = element('a');
  link.href = moduleUrl(module.name);
  link.dataset.moduleId = module.id;
  link.className = 'module-link';
  link.title = module.name;
  if (module.id === selected) link.setAttribute('aria-current', 'true');
  link.append(element('code', module.leaf));
  if (module.prefix) link.append(element('small', module.prefix));
  link.setAttribute('aria-label', module.name);
  return link;
}

function renderList(list, ids) {
  list.replaceChildren(...ids.map(id => {
    const row = element('li');
    row.append(moduleLink(modules[id]));
    return row;
  }));
}

function renderPager(container, total, page, size, changePage, list, label) {
  container.replaceChildren();
  if (total <= size) return;
  const previous = element('button', 'Previous');
  const next = element('button', 'Next');
  previous.type = next.type = 'button';
  previous.setAttribute('aria-label', 'Previous ' + label + ' page');
  next.setAttribute('aria-label', 'Next ' + label + ' page');
  previous.disabled = page === 0;
  next.disabled = (page + 1) * size >= total;

  function move(offset) {
    changePage(page + offset);
    list.querySelector('a')?.focus();
  }

  previous.addEventListener('click', () => move(-1));
  next.addEventListener('click', () => move(1));
  const from = count.format(page * size + 1);
  const to = count.format(Math.min(total, (page + 1) * size));
  container.append(previous, element('span', from + '–' + to + ' of ' + count.format(total)), next);
}

function renderSearch() {
  const resultCount = matches.length;
  const start = searchPage * searchPageSize;
  ui['match-count'].textContent = resultCount
    ? count.format(resultCount) + (resultCount === 1 ? ' module' : ' modules')
    : 'No matching modules';
  renderList(ui['search-results'], matches.slice(start, start + searchPageSize));
  renderPager(ui['search-pages'], resultCount, searchPage, searchPageSize, page => {
    searchPage = page;
    renderSearch();
  }, ui['search-results'], 'search');
}

function search() {
  const query = ui['module-search'].value.trim().toLowerCase().replace(/\.lean$/, '').replaceAll('/', '.');
  const terms = query ? query.split(/\s+/) : [];
  const library = ui['library-filter'].value;
  matches = modules.filter(module =>
    (!library || module.library === library) && terms.every(term => module.searchName.includes(term))
  );
  if (terms.length) {
    const rank = module => {
      if (module.searchName === query) return 0;
      if (module.searchLeaf === query) return 1;
      if (module.searchLeaf.startsWith(query)) return 2;
      if (module.searchName.startsWith(query)) return 3;
      return 4;
    };
    matches.sort((a, b) => rank(a) - rank(b) || a.id - b.id);
  }
  matches = matches.map(module => module.id);
  searchPage = 0;
  renderSearch();
}

function drawEdges() {
  if (!ui['edge-layer'].getClientRects().length) return;
  const graph = ui.graph.getBoundingClientRect();
  const center = ui['selected-card'].getBoundingClientRect();
  const centerY = center.top - graph.top + center.height / 2;
  const paths = [];
  for (const [list, incoming] of [[ui['importer-list'], true], [ui['import-list'], false]]) {
    for (const link of list.querySelectorAll('a')) {
      const node = link.getBoundingClientRect();
      const nodeY = node.top - graph.top + node.height / 2;
      const x1 = (incoming ? node.right : center.right) - graph.left;
      const x2 = (incoming ? center.left : node.left) - graph.left - 2;
      const y1 = incoming ? nodeY : centerY;
      const y2 = incoming ? centerY : nodeY;
      const middle = (x1 + x2) / 2;
      const path = document.createElementNS(svg, 'path');
      path.setAttribute('d', ['M', x1, y1, 'C', middle, y1, middle, y2, x2, y2].join(' '));
      paths.push(path);
    }
  }
  ui.edges.replaceChildren(...paths);
}

function renderNeighbors(kind, ids, page, changePage) {
  const list = ui[kind + '-list'];
  ui[kind + '-count'].textContent = count.format(ids.length);
  ui[kind + '-empty'].hidden = ids.length > 0;
  renderList(list, ids.slice(page * neighborPageSize, (page + 1) * neighborPageSize));
  renderPager(ui[kind + '-pages'], ids.length, page, neighborPageSize, changePage, list, kind);
}

function renderGraph() {
  const module = modules[selected];
  renderNeighbors('importer', module.importers, importerPage, page => {
    importerPage = page;
    renderGraph();
  });
  renderNeighbors('import', module.imports, importPage, page => {
    importPage = page;
    renderGraph();
  });
  drawEdges();
}

function renderSelection() {
  const module = modules[selected];
  ui['module-name'].textContent = module.name;
  ui['module-source'].href = new URL(module.path.split('/').map(encodeURIComponent).join('/'), sourceBase);
  ui['external-detail'].hidden = module.externalImports.length === 0;
  ui['external-detail'].open = false;
  ui['external-heading'].textContent = 'External imports (' + count.format(module.externalImports.length) + ')';
  ui['external-imports'].replaceChildren(...module.externalImports.map(id => {
    const row = element('li');
    row.append(element('code', externalModules[id]));
    return row;
  }));
  renderGraph();
  // Preserve the filter, current search page and its focused result when possible.
  for (const link of ui['search-results'].querySelectorAll('a')) {
    if (Number(link.dataset.moduleId) === selected) link.setAttribute('aria-current', 'true');
    else link.removeAttribute('aria-current');
  }
}

function select(id, focus) {
  if (id !== selected) {
    selected = id;
    importerPage = 0;
    importPage = 0;
    renderSelection();
  }
  if (focus) ui['module-name'].focus();
}

function selectFromLocation(focus) {
  const requested = new URLSearchParams(location.search).get('module');
  const id = idsByName.get(requested);
  ui['selection-message'].hidden = !requested || id !== undefined;
  select(id ?? idsByName.get(defaultModule) ?? 0, focus);
}

async function load() {
  const response = await fetch('graphs/imports.json');
  if (!response.ok) throw new Error('Could not open module data (HTTP ' + response.status + ').');
  const data = await response.json();
  if (data.version !== 1 || !data.modules.length) throw new Error('Unknown module data format.');
  sourceBase = data.sourceBase;
  externalModules = data.externalModules;
  modules = data.modules.map(([name, path, imports, externalImports], id) => {
    const segments = path.slice(0, -'.lean'.length).split('/');
    const library = segments[0];
    const leaf = segments.pop();
    return {
      id, name, path, imports, externalImports, library, leaf, prefix: segments.join('.'),
      searchName: name.toLowerCase(), searchLeaf: leaf.toLowerCase(), importers: []
    };
  });
  idsByName = new Map(modules.map(module => [module.name, module.id]));
  for (const module of modules) {
    for (const target of module.imports) modules[target].importers.push(module.id);
  }

  for (const library of data.libraries) {
    const option = element('option', library);
    option.value = library;
    ui['library-filter'].append(option);
  }
  ui['selection-message'].textContent = 'The requested module was not found in this snapshot.';
  ui['load-status'].hidden = true;
  ui.workspace.hidden = false;
  selectFromLocation(false);
  search();

  ui['search-form'].addEventListener('submit', event => {
    event.preventDefault();
    if (matches.length) {
      openModule(matches[searchPage * searchPageSize]);
    }
  });
  ui['module-search'].addEventListener('input', search);
  ui['library-filter'].addEventListener('change', search);
  ui.workspace.addEventListener('click', event => {
    const link = event.target.closest('a[data-module-id]');
    if (!link || event.button !== 0 || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
    event.preventDefault();
    openModule(Number(link.dataset.moduleId));
  });
  window.addEventListener('popstate', () => selectFromLocation(true));
  const observer = new ResizeObserver(drawEdges);
  observer.observe(ui.graph);
  observer.observe(ui['selected-card']);
}

function openModule(id) {
  const url = moduleUrl(modules[id].name);
  if (url.href !== location.href) history.pushState(null, '', url);
  ui['selection-message'].hidden = true;
  select(id, true);
}

load().catch(error => {
  ui['load-status'].textContent = 'Module imports could not be loaded. ' + error.message;
  ui['load-status'].dataset.error = '';
});

/* The name and address of the repository. */
fetch('repository.json').then(response => response.json()).then(repository => {
  document.querySelector('.brand').textContent = repository.name;
  document.querySelectorAll('[data-repository]').forEach(link => { link.href = repository.repository + link.dataset.repository; });
}, () => {});
