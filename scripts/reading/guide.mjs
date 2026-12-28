/* Reading guides: from the structure of a Lean statement to the steps in which a reader compares it with
   the paper.

   Input: the records written by scripts/export-statements.lean. Output, for every statement:
   - objects      what the statement quantifies over, with the definitions behind each type
   - hypotheses   the conditions, in order
   - conclusion   the rest, as a tree that keeps the order of the quantifiers
   - notes        which objects an exceptional event can depend on
   - conventions  places where a convention of Lean matters (conventions.json)
   - library      the notions of Mathlib that the statement uses by name
   and for every definition of the project its content in the same form. */

import { readFileSync } from 'node:fs';
import { createVerbaliser, withCoordinates } from './verbalise.mjs';

export const conventions = JSON.parse(readFileSync(new URL('conventions.json', import.meta.url), 'utf8'));
const phrases = JSON.parse(readFileSync(new URL('phrases.json', import.meta.url), 'utf8'));

const plain = piece => typeof piece === 'string' ? piece : piece[0] === -3 ? plain(piece[2]) : piece.slice(1).map(plain).join('');
const isConstant = (term, ...names) => Array.isArray(term) && term[0] === 'c' && names.includes(term[1]);

/** Notions that need no explanation of their own. */
const familiar = new Set(['MeasureTheory.ae', 'Filter.EventuallyEq', 'Filter.EventuallyLE', 'Subtype', 'Subtype.val', 'Set', 'Set.Elem', 'RingHom.id', 'DFunLike.coe', 'MeasureTheory.AEEqFun.cast', 'inferInstance', 'Function.comp', 'And', 'Or', 'Not', 'Iff', 'Exists', 'ite', 'dite', 'setOf', 'Set.ofPred', 'Nonempty', 'True', 'False', 'Prod.mk', 'Matrix.vecCons', 'Nat.cast', 'Int.cast', 'Rat.cast', 'NNReal.toReal', 'Real.toEReal', 'MeasureTheory.ProbabilityMeasure.toMeasure', 'Function.onFun']);

/** Visit every term of an outline, a formula or a type record. */
function eachTerm(node, visit) {
  if (!node || typeof node !== 'object') return;
  if (Array.isArray(node)) { node.forEach(entry => eachTerm(entry, visit)); return; }
  for (const [key, value] of Object.entries(node)) {
    if (key === 'term') visit(value);
    else if (key === 'type' && node.k === 'structure') continue;
    else if (!['lean', 'is', 'links', 'params', 'sig', 'body'].includes(key)) eachTerm(value, visit);
  }
}
/** Visit every application in a term. */
function eachApplication(term, visit) {
  if (!Array.isArray(term)) return;
  // `L^p` as a type is the set of all x in L^0 with x ∈ L^p. Only the set itself is of interest.
  if (isConstant(term, 'Subtype') && isConstant(term[2][0]?.[3], 'Membership.mem')) { eachApplication(term[2][0][3][2][0], visit); return; }
  if (term[0] === 'c') visit(term);
  for (const part of term) {
    if (Array.isArray(part)) eachApplication(part, visit);
    else if (part && typeof part === 'object') for (const list of Object.values(part)) if (Array.isArray(list)) eachApplication(list, visit);
  }
}

/* ---------- Conventions ---------- */

const literal = term => Array.isArray(term) && (term[0] === 'n' ? Number(term[1]) : null);
/** Whether a term is seen to be positive or nonnegative from its form alone. */
function sign(term) {
  if (typeof literal(term) === 'number') return literal(term) > 0 ? 2 : 1;
  if (isConstant(term, 'Real.exp', 'Real.pi')) return 2;
  if (isConstant(term, 'abs', 'Norm.norm', 'Dist.dist', 'Real.sqrt', 'NNReal.toReal', 'ENNReal.toReal', 'Nat.cast', 'MeasureTheory.Measure.real')) return 1;
  if (isConstant(term, 'Nat.factorial')) return 2;
  if (isConstant(term, 'HMul.hMul', 'HDiv.hDiv')) return Math.min(...term[2].map(sign));
  if (isConstant(term, 'HAdd.hAdd')) { const [a, b] = term[2].map(sign); return a && b ? Math.max(a, b) : 0; }
  if (isConstant(term, 'HPow.hPow')) { const base = sign(term[2][0]); return base === 2 ? 2 : base || (literal(term[2][1]) % 2 === 0 ? 1 : 0); }
  return 0;
}
const exceptions = {
  'nonzero denominator': ([a, b]) => sign(b ?? a) === 2,
  'nonnegative': ([a]) => sign(a) > 0,
  'numeral': ([a]) => sign(a) > 0,
};
const rules = new Map();
for (const [id, rule] of Object.entries(conventions)) {
  for (const entry of rule.constants) {
    const [name, on] = entry.split('@');
    if (!rules.has(name)) rules.set(name, []);
    rules.get(name).push({ id, on, unless: exceptions[rule.unless] });
  }
}
/** Whether an exponent is a whole number, so that x^p is an ordinary power. */
const wholeExponent = term => { const p = term[2]?.[1]; return p && (Number.isInteger(literal(p)) || isConstant(p, 'Nat.cast')); };

function conventionsIn(sources, verbaliser) {
  const found = new Map();
  for (const source of sources) eachTerm(source, term => eachApplication(term, application => {
    for (const { id, on, unless } of rules.get(application[1]) ?? []) {
      const acts = application[3]?.y;
      if (on === 'Real/Real') { if (acts !== 'Real' || application[3].z !== 'Real' || wholeExponent(application)) continue; }
      else if (on ? acts !== on : id === 'division' && ['Nat', 'Int'].includes(acts)) continue;
      if (unless?.(application[2])) continue;
      if (!found.has(id)) found.set(id, new Set());
      if (application[2].length) found.get(id).add(verbaliser.math(application));
    }
  }));
  return [...found].map(([id, places]) => {
    const shown = [...places].sort((a, b) => a.length - b.length).slice(0, 3);
    return { id, ...(shown.length ? { places: shown } : {}), ...(places.size > shown.length ? { more: places.size - shown.length } : {}) };
  });
}

/* ---------- Guides ---------- */

export function createGuides({ records, notation, isProject, isHelper }) {
  const verbaliser = createVerbaliser({ records, notation, isLibrary: record => !isProject(record) });
  const { words, describe, typeWords, math } = verbaliser;

  /** Join the variables of consecutive quantifiers and the conditions on them into one line. */
  function tree(node) {
    if (['all', 'exists', 'unique', 'almost', 'eventually', 'structure'].includes(node.k)) {
      if (node.k === 'all' || node.k === 'structure') return { ...every(node), kind: 'all' };
      const what = describe([{ name: node.n, type: node.type.term }]);
      const start = { exists: `there exists ${verbaliser.withArticle(what)} such that`, unique: `there is exactly one ${what} such that` }[node.k]
        ?? (node.k === 'almost' ? `for $${math(node.measure.term)}$-almost every ${what}` : `eventually, for $${math(['v', node.n])}$ along $${math(node.filter.term)}$`);
      return { say: start, kind: node.k, lean: [], then: tree(node.then) };
    }
    switch (node.k) {
      case 'if': {
        const conditions = [];
        let inner = node;
        while (inner.k === 'if') { conditions.push(tree(inner.p)); inner = inner.then; }
        return { if: conditions, then: tree(inner) };
      }
      case 'and': return { all: node.parts.map(tree) };
      case 'or': return { any: node.parts.map(tree) };
      case 'iff': return { same: node.parts.map(tree) };
      case 'let': return node.value.term === 0 ? tree(node.then) : { say: `with $${math(['v', node.n])}=${math(node.value.term)}$`, lean: [node.value.lean], then: tree(node.then) };
      default: return { say: words(node.term), lean: [node.lean] };
    }
  }
  /** "for every x such that A, and every y such that B". */
  function every(node) {
    const groups = [], lean = [];
    let inner = node;
    while (['all', 'structure'].includes(inner.k)) {
      const variables = [], conditions = [];
      while (['all', 'structure'].includes(inner.k)) { variables.push({ name: inner.n, type: inner.type.term }); inner = inner.then; }
      if (!few(inner)) { groups.push(`every ${describe(variables)}`); break; }
      while (inner.k === 'if' && inner.p.k === 'leaf') { conditions.push(words(inner.p.term)); lean.push(inner.p.lean); inner = inner.then; }
      groups.push(`every ${describe(variables)}${conditions.length ? ` such that ${series(conditions)}` : ''}`);
    }
    return { say: `for ${groups.join(', and ')}`, lean, then: tree(inner) };
  }
  /** Up to three short conditions fit into the sentence. More of them are shown as a list. */
  function few(node) {
    let count = 0, length = 0;
    for (; node.k === 'if' && node.p.k === 'leaf'; node = node.then) { count++; length += plain(node.p.lean).length; }
    return count <= 3 && length <= 120;
  }
  const series = entries => entries.length < 2 ? entries.join('') : `${entries.slice(0, -1).join(', ')} and ${entries.at(-1)}`;

  /** The objects that a statement quantifies over, with the role of each. */
  function objectsOf(outline) {
    const found = [];
    const add = (node, role) => {
      if (node.k === 'structure') { if (role === 'given') found.push({ key: null, names: [], role: 'structure', is: typeWords(node.type.term), lean: node.type.lean }); return; }
      const key = JSON.stringify([node.type.term, role]);
      const same = found.find(entry => entry.key === key);
      const name = math(['v', node.n]);
      if (same) { if (!same.names.includes(name)) same.names.push(name); return; }
      found.push({ key, names: [name], role, is: typeWords(node.type.term), lean: node.type.lean, ...(node.type.parts ? { parts: node.type.parts } : {}) });
    };
    const walk = (node, given) => {
      if (!node) return;
      if (node.type) {
        const role = given && ['all', 'structure'].includes(node.k) ? 'given' : { all: 'every', exists: 'exists', unique: 'exactly one', almost: 'almost every', eventually: 'eventually' }[node.k];
        add(node, role);
      }
      const still = given && ['all', 'structure', 'if'].includes(node.k);
      if (node.p) walk(node.p, false);
      (node.parts ?? []).forEach(part => walk(part, false));
      walk(node.then, still);
    };
    walk(outline, true);
    return found.map(({ key, ...entry }) => entry);
  }

  /** What the exceptional event of an almost sure statement can depend on. */
  function eventsOf(outline) {
    const events = [];
    const isData = node => !(Array.isArray(node.type.term) && node.type.term[0] === 's');
    const walk = (node, before) => {
      if (!node) return;
      if (node.p) walk(node.p, []);
      (node.parts ?? []).forEach(part => walk(part, before));
      if (node.k === 'almost') {
        const after = [];
        const collect = inner => { if (!inner) return; if (inner.k === 'all') after.push(math(['v', inner.n])); (inner.parts ?? []).forEach(collect); collect(inner.then); };
        collect(node.then);
        events.push({ before, after: [...new Set(after)], variable: math(['v', node.n]) });
        return;
      }
      walk(node.then, node.k === 'all' && isData(node) ? [...before, math(['v', node.n])] : before);
    };
    walk(outline, []);
    const seen = new Set();
    return events.filter(event => event.before.length || event.after.length).filter(event => { const key = JSON.stringify(event); if (seen.has(key)) return false; seen.add(key); return true; });
  }

  /** Notions of Mathlib that a reader may want to look up: those with a name in the text. */
  function libraryIn(sources) {
    const names = new Set();
    for (const source of sources) eachTerm(source, term => eachApplication(term, ([, name]) => {
      const record = records.get(name);
      if (!record || isProject(record) || isHelper(record) || record.kind === 'instance' || familiar.has(name)) return;
      const entry = phrases[name];
      if (!entry || entry.words || entry.noun) names.add(name);
    }));
    return [...names];
  }

  const aboutTerms = sources => {
    const found = conventionsIn(sources, verbaliser), library = libraryIn(sources);
    return { ...(found.length ? { conventions: found } : {}), ...(library.length ? { library } : {}) };
  };

  function statementGuide(record) {
    let rest = record.outline;
    const hypotheses = [];
    while (['all', 'structure', 'if'].includes(rest.k)) {
      if (rest.k === 'if') hypotheses.push({ ...tree(rest.p), ...(rest.n ? { name: rest.n } : {}) });
      rest = rest.then;
    }
    const events = eventsOf(record.outline);
    return { objects: objectsOf(record.outline), hypotheses, conclusion: tree(rest), ...(events.length ? { events } : {}), ...aboutTerms([record.outline]) };
  }

  /** The content of a definition: a statement, a formula, or the components of a structure. */
  function definitionGuide(record) {
    const out = {};
    if (record.outline) out.says = tree(record.outline);
    else if (record.term) out.formula = formulaOf(record);
    if (record.parts) out.parts = record.parts.map(part => part.outline ? { says: tree(part.outline) } : { is: typeWords(part.type.term), ...(part.type.parts ? { parts: part.type.parts } : {}) });
    if (record.behind) out.behind = record.behind;
    const events = record.outline ? eventsOf(record.outline) : [];
    if (events.length) out.events = events;
    return { ...out, ...aboutTerms([record.outline ?? null, record.term ? { term: record.term } : null, record.parts ?? null]) };
  }

  /** `f(x) = body`, or `f(x)(y) = body` when the body is itself a function. */
  function formulaOf(record) {
    const written = (record.params ?? []).map((parameter, index) => ({ parameter, index })).filter(({ parameter }) => !parameter.k);
    let args = written.map(({ parameter, index }) => parameter.p ? 0 : ['v', parameter.n ?? `x_${index}`, index]);
    let body = record.term, extra = [];
    while (body[0] === 'l') {
      const point = withCoordinates(body[1], body[2], body[3]);
      extra.push(point.names.length > 1 ? point.names.reduceRight((b, a) => b ? ['c', 'Prod.mk', [['v', a], b]] : ['v', a], null) : ['v', body[1]]);
      body = point.body;
    }
    const left = ['c', record.name, args], applied = extra.length ? ['@', left, extra] : left;
    return { left: math(applied), right: verbaliser.isProposition(body) ? verbaliser.sentenceOrMath(body) : math(body) };
  }

  /** Variables of a declaration that its wording does not show. This is an error in a template or in
      verbalise.mjs. */
  function lostIn(record) {
    const lost = new Set();
    eachTerm([record.outline ?? null, record.term ? { term: record.term } : null, record.parts ?? null], term => verbaliser.lost(term).forEach(name => lost.add(name)));
    return [...lost];
  }

  return { lostIn, statementGuide, definitionGuide, verbaliser };
}
