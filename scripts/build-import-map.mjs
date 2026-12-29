import { existsSync } from 'node:fs';
import { readFile, readdir, writeFile } from 'node:fs/promises';
import { projectLibraries } from './lake.mjs';

const root = new URL('../', import.meta.url);
const output = new URL('docs/graphs/imports.json', root);
const args = process.argv.slice(2);

if (args.length > 1 || (args.length === 1 && args[0] !== '--check')) {
  console.error('Usage: node scripts/build-import-map.mjs [--check]');
  process.exit(1);
}

const plain = /^(?:[\p{L}_][\p{L}\p{N}_'!?]*)$/u;

function moduleComponent(part) {
  return plain.test(part) ? part : '«' + part + '»';
}

function headerImports(source, path) {
  const identifier = /(?:«[^»]*»|[\p{L}_][\p{L}\p{N}_'!?]*)(?:\.(?:«[^»]*»|[\p{L}_][\p{L}\p{N}_'!?]*))*/uy;
  const whitespace = /\s*/y;
  let cursor = 0;

  function token() {
    while (cursor < source.length) {
      whitespace.lastIndex = cursor;
      whitespace.exec(source);
      cursor = whitespace.lastIndex;
      if (source.startsWith('--', cursor)) {
        const newline = source.indexOf('\n', cursor);
        cursor = newline < 0 ? source.length : newline + 1;
      } else if (source.startsWith('/-', cursor) && !['-', '!'].includes(source[cursor + 2])) {
        cursor += 2;
        let depth = 1;
        while (depth && cursor < source.length) {
          if (source.startsWith('/-', cursor)) {
            depth++;
            cursor += 2;
          } else if (source.startsWith('-/', cursor)) {
            depth--;
            cursor += 2;
          } else {
            cursor++;
          }
        }
        if (depth) throw new Error('Unterminated header comment in ' + path);
      } else {
        break;
      }
    }
    identifier.lastIndex = cursor;
    const result = identifier.exec(source);
    if (result) cursor = identifier.lastIndex;
    return result?.[0];
  }

  const names = new Set();
  let next = token();
  if (next === 'module') next = token();
  if (next === 'prelude') next = token();
  while (next) {
    if (next === 'public') next = token();
    if (next === 'meta') next = token();
    if (next !== 'import') break;
    next = token();
    if (next === 'all') next = token();
    if (!next) throw new Error('Missing module name in import header of ' + path);
    names.add(next.replace(/«([^»]*)»/g, (_, part) => moduleComponent(part)));
    next = token();
  }
  return [...names].sort();
}

async function findModules(directory) {
  const entries = await readdir(new URL(directory + '/', root), { withFileTypes: true });
  const files = [];
  for (const entry of entries) {
    const path = directory + '/' + entry.name;
    if (entry.isDirectory()) files.push(...await findModules(path));
    else if (entry.isFile() && entry.name.endsWith('.lean')) files.push(path);
  }
  return files;
}

const libraries = projectLibraries(root);

const pathGroups = await Promise.all(libraries.map(async library => {
  const topLevel = library + '.lean';
  return [...(existsSync(new URL(topLevel, root)) ? [topLevel] : []), ...(existsSync(new URL(library, root)) ? await findModules(library) : [])];
}));

const modules = pathGroups.flat().map(path => ({
  path,
  name: path.slice(0, -'.lean'.length).split('/').map(moduleComponent).join('.')
})).sort((a, b) => a.name < b.name ? -1 : Number(a.name > b.name));
const idByName = new Map(modules.map(({ name }, id) => [name, id]));
if (idByName.size !== modules.length) throw new Error('Duplicate Lean module name');

const externalNames = new Set();
let edgeCount = 0;
for (let start = 0; start < modules.length; start += 64) {
  await Promise.all(modules.slice(start, start + 64).map(async module => {
    const imports = headerImports(await readFile(new URL(module.path, root), 'utf8'), module.path);
    module.imports = [];
    module.external = [];
    for (const imported of imports) {
      const id = idByName.get(imported);
      if (id !== undefined) {
        if (imported === module.name) throw new Error('Module imports itself: ' + module.name);
        module.imports.push(id);
        edgeCount++;
      } else {
        if (libraries.some(library => imported === library || imported.startsWith(library + '.'))) {
          throw new Error(module.name + ' imports a missing project module: ' + imported);
        }
        externalNames.add(imported);
        module.external.push(imported);
      }
    }
  }));
}

const external = [...externalNames].sort();
const externalIdByName = new Map(external.map((name, id) => [name, id]));

const { repository, startModule } = JSON.parse(await readFile(new URL('../docs/repository.json', import.meta.url), 'utf8'));
// The page opens at `startModule` of docs/repository.json, or at the module with the most project imports.
if (startModule && !idByName.has(startModule)) throw new Error('docs/repository.json: there is no module ' + startModule);
const start = idByName.get(startModule) ?? modules.reduce((best, module, id) => module.imports.length > modules[best].imports.length ? id : best, 0);
// IDs are row indices. Reverse imports are derived from these same direct edges in the browser.
const lines = [
  '{',
  '  "version": 1,',
  `  "sourceBase": "${repository}/blob/main/",`,
  '  "start": ' + start + ',',
  '  "libraries": ' + JSON.stringify(libraries) + ',',
  '  "columns": ["name","path","imports","externalImports"],',
  '  "modules": [',
  modules.map(module => '    ' + JSON.stringify([
    module.name, module.path, module.imports, module.external.map(name => externalIdByName.get(name))
  ])).join(',\n'),
  '  ],',
  '  "externalModules": ' + JSON.stringify(external),
  '}',
  ''
];
const result = lines.join('\n');
const summary = modules.length + ' modules, ' + edgeCount + ' direct project imports';

if (args.includes('--check')) {
  const current = await readFile(output, 'utf8').catch(error => {
    if (error.code === 'ENOENT') return null;
    throw error;
  });
  if (current !== result) {
    console.error('docs/graphs/imports.json is stale. Run node scripts/build-import-map.mjs.');
    process.exitCode = 1;
  } else {
    console.log('Import map up to date (' + summary + ').');
  }
} else {
  await writeFile(output, result);
  console.log('Wrote docs/graphs/imports.json (' + summary + ').');
}
