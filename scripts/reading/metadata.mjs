/* What an author says about a declaration, in one of two places with the same fields:

   - the docstring in Lean, as lines `Field: text` after the description,
   - docs/statements/PAPER-definitions.md, as `**Field.** text`, for declarations whose Lean source
     has no such lines. The docstring takes precedence.

   Fields: Name, Meaning, Notation, Reads, Arguments, Example, Paper. The style guide says how to write them.
   In Notation and Reads, `{β}` stands for the argument with that name in the Lean definition. */

const fields = ['name', 'meaning', 'notation', 'reads', 'arguments', 'example', 'paper'];

/** Split a docstring into its description and its fields. A field ends at the next field or blank line. */
export function readDocstring(doc) {
  const own = {}, text = [];
  let current = null;
  for (const line of (doc ?? '').split('\n')) {
    const match = line.match(/^\s*(Name|Notation|Reads|Arguments|Example|Paper):\s*(.*)$/);
    if (match) { current = match[1].toLowerCase(); own[current] = match[2].trim(); }
    else if (!line.trim()) { current = null; text.push(line); }
    else if (current) own[current] += `\n${line.trim()}`;
    else text.push(line);
  }
  return { fields: own, text: text.join('\n').trim() };
}

/* Docstrings can refer to labels of a LaTeX source, to line numbers and to private lists. These say nothing
   to a reader of the site. A label at the start is removed, and a sentence that contains one is left out.
   Without its first sentence a docstring is not shown, since the others refer to it. */
const internal = /\b[A-Z]{2,3}(?:-[A-Z])?\d+[a-z]?\b|\b[A-Z]{2,4}-[A-Z]?\d+\b|\b(?:sec|subsec|lem|prop|thm|cor|main|app|eq|rem|def|[LPTCDE]):[A-Za-z]|\([A-Z]\d+\)|ERRATA|\blines? \d+|\bRuns? \d+|\w+\.md\b|\bWP\d|\bDOV\b|FINAL-HEADLINE|[Pp]acket|[Ss]ealed|\b[Ff]rozen\b|\bprovider\b/;
const label = /^\s*(?:Appendix, )?`?(?:sec|subsec|lem|prop|thm|cor|main|app|eq|rem|def|[LPTCDE]):[\w:>.\-]*?`?(?:\s*\([ivx]+\))?(?:\.[ivx]+)?`?\s*[.:,]\s+/;
const codes = /^\s*`[A-Z]\d+`(?:\s*(?:,|and|\/)\s*`[A-Z]\d+`)*\s*[:.]\s+/;   // `S7`, `S9`: …
export const hasInternalLabels = doc => internal.test(doc ?? '');
export function publicDocstring(doc) {
  if (!hasInternalLabels(doc) && !codes.test(doc ?? '')) return doc;
  const sentences = doc.replace(label, '').replace(codes, '').split(/(?<=[.!?])\s+(?=[A-Z`\\(])/);
  if (internal.test(sentences[0])) return undefined;
  const text = sentences.filter(sentence => !internal.test(sentence)).join(' ').trim();
  return text && text[0].toUpperCase() + text.slice(1);
}

/** The arguments that a user of a definition writes: name, or place when it has none, and position. */
const writtenArguments = record => (record.params ?? []).filter(parameter => !parameter.k).map((parameter, index) => ({ key: parameter.n ?? String(index + 1), index }));

/** Turn `{β}` into the position of the argument. */
function template(text, record) {
  const places = new Map(writtenArguments(record).map(({ key, index }) => [key, index]));
  return text.replace(/\{([^{}\s\\|:!]+)((?:\|x|\|body)?(?::\d+)?!?)\}/g, (whole, key, rest) => {
    if (places.has(key)) return `{${places.get(key)}${rest}}`;
    // Braces of TeX such as \mathrm{exp} or x_{12} are left alone.
    if (/^[\w,+-]*$/.test(key) && !rest) return whole;
    throw new Error(`${record.name}: "${key}" is not one of the arguments ${[...places.keys()].join(', ')}`);
  });
}

/* A repository can define the same object twice, for example once in the module that a reader sees and once
   for the proofs. Two definitions have the same content if their values agree up to the names of variables
   and of definitions that have the same content themselves. The metadata of one then holds for the other. */
export function contentKeys(records, isProject) {
  const known = new Map();
  const written = record => (record.params ?? []).map((parameter, index) => ({ parameter, index })).filter(({ parameter }) => !parameter.k).map(({ index }) => index);
  function key(name) {
    if (known.has(name)) return known.get(name);
    known.set(name, name);   // a definition that refers to itself keeps its name
    const record = records.get(name);
    if (!record || !isProject(record) || !(record.outline || record.term) || record.kind === 'theorem') return name;
    const content = JSON.stringify([written(record).length, record.outline ? statement(record.outline, new Map()) : term(record.term, new Map())]);
    known.set(name, content);
    return content;
  }
  /** An abbreviation stands for its value. */
  function unfolded(name, args) {
    const record = records.get(name);
    if (record?.kind !== 'abbreviation' || !isProject(record) || !record.term) return null;
    const places = written(record);
    if (args.length !== places.length) return null;
    const values = new Map(places.map((place, index) => [place, args[index]]));
    let complete = true;
    const fill = part => {
      if (!Array.isArray(part)) return part;
      if (part[0] === 'v' && part.length === 3) { if (!values.has(part[2])) complete = false; return values.get(part[2]) ?? part; }
      return part.map(fill);
    };
    const value = fill(record.term);
    return complete ? value : null;
  }
  const bound = (names, name) => new Map(names).set(name, names.size);
  function term(part, names) {
    if (!Array.isArray(part)) return part && typeof part === 'object' ? Object.fromEntries(Object.entries(part).map(([field, value]) => [field, Array.isArray(value) ? value.map(entry => term(entry, names)) : null])) : part;
    switch (part[0]) {
      case 'v': return part.length === 3 ? ['p', part[2]] : ['v', names.get(part[1]) ?? part[1]];
      case 'l': case 'a': case 'd': case 'w': if (part.length === 4) return [part[0], term(part[2], names), term(part[3], bound(names, part[1]))]; break;
      case 'c': {
        const value = unfolded(part[1], part[2]);
        return value ? term(value, names) : ['c', key(part[1]), ...part.slice(2).map(entry => term(entry, names))];
      }
    }
    return part.map(entry => term(entry, names));
  }
  function statement(node, names) {
    const inner = node.n === undefined ? names : bound(names, node.n);
    return [node.k, node.type && term(node.type.term, names), node.term && term(node.term, names), node.measure && term(node.measure.term, names), node.filter && term(node.filter.term, names), node.value && term(node.value.term, names), node.p && statement(node.p, names), node.parts?.map(entry => statement(entry, names)), node.then && statement(node.then, inner)];
  }
  return key;
}

/** All metadata, and the templates that the verbaliser uses. */
export function collectMetadata({ records, isProject, sections }) {
  const about = new Map(), notation = new Map();
  for (const record of records.values()) {
    if (!isProject(record)) continue;
    const { fields: own, text } = readDocstring(record.doc);
    if (record.doc) {
      if (hasInternalLabels(text)) record.internalLabels = true;
      record.doc = publicDocstring(text);
    }
    for (const part of [...(record.fields ?? []), ...(record.ctors ?? [])]) if (part.doc) part.doc = publicDocstring(part.doc);
    const entry = { ...(sections.get(record.name) ?? {}), ...own };
    if (!Object.keys(entry).length) continue;
    for (const key of Object.keys(entry)) if (!fields.includes(key)) throw new Error(`${record.name}: unknown field ${key}`);
    about.set(record.name, entry);
    const phrase = {};
    for (const text of [entry.notation, entry.reads]) if (text) {
      // A reader has to see every argument. Only the structure that a field belongs to can be left out.
      const hidden = writtenArguments(record).filter(({ key, index }) => !record.params.filter(parameter => !parameter.k)[index].p && key !== 'self' && !new RegExp(`\\{${key.replace(/[.*+?^$()|[\]\\]/g, '\\$&')}(?:\\||:|\\}|!)`).test(text));
      if (hidden.length) throw new Error(`${record.name}: the wording does not show ${hidden.map(({ key }) => key).join(', ')}`);
    }
    if (entry.notation) phrase.math = template(entry.notation.replace(/^\$|\$$/g, ''), record);
    if (entry.reads) phrase.words = template(entry.reads.replace(/\.$/, ''), record);
    const self = writtenArguments(record).findIndex(({ key }) => key === 'self');
    if (self >= 0) phrase.omits = [self];
    if (phrase.math || phrase.words) notation.set(record.name, phrase);
  }
  // Definitions with the same content share their metadata.
  const key = contentKeys(records, isProject), described = new Map();
  for (const name of about.keys()) if (about.get(name).name && !described.has(key(name))) described.set(key(name), name);
  for (const record of records.values()) {
    if (!isProject(record) || about.has(record.name) || !(record.term || record.outline) || record.kind === 'theorem') continue;
    const source = described.get(key(record.name));
    if (!source) continue;
    const names = entry => writtenArguments(entry).map(argument => argument.key).join();
    const { arguments: own, ...entry } = about.get(source);
    about.set(record.name, { ...entry, ...(own && names(record) === names(records.get(source)) ? { arguments: own } : {}), like: source });
    if (notation.has(source)) notation.set(record.name, notation.get(source));
  }
  return { about, notation };
}
