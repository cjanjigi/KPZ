/* Mathematical wording for Lean terms.

   A term is the nested array written by scripts/export-statements.lean. This module turns it into TeX
   or into a sentence. phrases.json has one template for each Mathlib constant. A definition of the
   project takes its template from its metadata. A constant without a template is written as a
   function, `\mathsf{name}(x,y)`, so every term has a wording and nothing is left out silently.

   Templates
     {0}      argument 0. {0:70} adds parentheses if its precedence is below 70.
     {0|x}    the variable of argument 0, a function x ↦ e, and {0|body} its value e.
     {h0}     an argument that Lean fills in and that no written argument shows.
     {0!}     argument 0 as a sentence. */

import { readFileSync } from 'node:fs';

const phrases = JSON.parse(readFileSync(new URL('phrases.json', import.meta.url), 'utf8'));
const atom = 100, application = 90, relation = 50, connective = 30, weakest = 0;

/* ---------- Names ---------- */

const greek = { α: 'alpha', β: 'beta', γ: 'gamma', δ: 'delta', ε: 'varepsilon', ζ: 'zeta', η: 'eta', θ: 'theta', ι: 'iota', κ: 'kappa', λ: 'lambda', μ: 'mu', ν: 'nu', ξ: 'xi', π: 'pi', ρ: 'rho', σ: 'sigma', τ: 'tau', υ: 'upsilon', φ: 'varphi', χ: 'chi', ψ: 'psi', ω: 'omega', Γ: 'Gamma', Δ: 'Delta', Θ: 'Theta', Λ: 'Lambda', Ξ: 'Xi', Π: 'Pi', Σ: 'Sigma', Φ: 'Phi', Ψ: 'Psi', Ω: 'Omega', ℱ: 'mathcal F', ℙ: 'mathbb P', ℓ: 'ell', 𝔖: 'mathfrak S', 𝓕: 'mathcal F', 𝒢: 'mathcal G', ℋ: 'mathcal H', 𝕜: 'Bbbk' };
/** Letters that are spelled out in Lean, for example because λ is a keyword there. */
const spelledGreek = { lam: 'lambda', lambda: 'lambda', eps: 'varepsilon', epsilon: 'varepsilon', phi: 'varphi', Lam: 'Lambda', ...Object.fromEntries(['alpha', 'beta', 'gamma', 'delta', 'zeta', 'eta', 'theta', 'iota', 'kappa', 'mu', 'nu', 'xi', 'pi', 'rho', 'sigma', 'tau', 'chi', 'psi', 'omega', 'Gamma', 'Delta', 'Theta', 'Sigma', 'Phi', 'Psi', 'Omega'].map(name => [name, name])) };
const subscripts = '₀₁₂₃₄₅₆₇₈₉', letters = { '₊': '+', '₋': '-', 'ₐ': 'a', 'ₑ': 'e', 'ₕ': 'h', 'ᵢ': 'i', 'ⱼ': 'j', 'ₖ': 'k', 'ₗ': 'l', 'ₘ': 'm', 'ₙ': 'n', 'ₒ': 'o', 'ₚ': 'p', 'ᵣ': 'r', 'ₛ': 's', 'ₜ': 't', 'ᵤ': 'u', 'ᵥ': 'v', 'ₓ': 'x', '⁺': '^+', '⁻': '^-' };

/** The TeX of a variable: `x₁` is x_1, `μ'` is \mu' and `hst` is \mathit{hst}. */
export function variable(name) {
  let base = '', below = '', primes = '', above = '';
  const [head, ...rest] = name.replace(/✝.*$/, '').replace(/^_+(?=.)/, '').split('_');
  for (const c of head) {
    if (subscripts.includes(c)) below += subscripts.indexOf(c);
    else if (letters[c]?.startsWith('^')) above += letters[c].slice(1);
    else if (letters[c]) below += letters[c];
    else if (c === "'" || c === '′') primes += "'";
    else base += c;
  }
  if (!base) base = head;
  below = [below, ...rest].filter(Boolean).join(',');
  const spelled = spelledGreek[base];
  const symbols = [...base];
  const simple = spelled ? `\\${spelled}` : symbols.length === 1 ? (greek[base] ? `\\${greek[base]}` : base)
    : greek[symbols[0]] && !rest.length && symbols.length === 2 ? `\\${greek[symbols[0]]}_{${symbols[1]}}` : `\\mathit{${base}}`;
  const lower = /^[\d+,-]*$|^.$/.test(below) ? below : [...below].length > 1 ? `\\mathrm{${below}}` : below;
  return `${simple.includes(' ') ? `{${simple}}` : simple}${primes}${above ? `^{${above}}` : ''}${lower ? `_{${lower}}` : ''}`;
}

const lastName = name => name.replace(/^_private\..*?\.0\./, '').split('.').at(-1).replace(/✝.*$/, '');
/** A Lean name set as an operator in a formula. */
const operator = name => { const last = lastName(name); return [...last].length === 1 ? variable(last) : `\\mathsf{${last.replace(/_/g, '\\_')}}`; };

/* ---------- Terms ---------- */

const isTag = (term, tag) => Array.isArray(term) && term[0] === tag;
const isConstant = (term, ...names) => isTag(term, 'c') && names.includes(term[1]);
const isProof = term => term === 0;
const details = term => term[3] ?? {};

/* A point q of A × (B × C) is written (q₁,q₂,q₃), and q.2.1 is written q₂. */
const factors = type => isConstant(type, 'Prod') ? [type[2][0], ...factors(type[2][1])] : [type];
function coordinate(term) {
  let steps = '', inner = term;
  while (isConstant(inner, 'Prod.fst', 'Prod.snd') && inner[2].length === 1) { steps = (inner[1] === 'Prod.fst' ? '1' : '2') + steps; inner = inner[2][0]; }
  return steps && isTag(inner, 'v') && inner.length === 2 ? { name: inner[1], steps } : null;
}
/** Replace the projections of the variable `name` by named coordinates. */
export function withCoordinates(name, type, body) {
  const count = factors(type).length;
  if (count < 2) return { names: [name], body };
  const names = Array.from({ length: count }, (_, i) => `${name}_${i + 1}`);
  let whole = false;
  const replace = term => {
    if (!Array.isArray(term)) return term;
    // The component of a pair can be a function with arguments of its own, as in q.1 i.
    if (isConstant(term, 'Prod.fst', 'Prod.snd') && term[2].length > 1) return replace(['@', ['c', term[1], [term[2][0]]], term[2].slice(1)]);
    const found = coordinate(term);
    if (found?.name === name && /^2*1?$/.test(found.steps)) {
      const first = found.steps.replace(/1$/, '').length;
      if (found.steps.endsWith('1') ? first < count - 1 : first < count) {
        const rest = names.slice(first);
        return found.steps.endsWith('1') || rest.length === 1 ? ['v', names[first]] : rest.reduceRight((b, a) => b ? ['c', 'Prod.mk', [['v', a], b]] : ['v', a], null);
      }
    }
    if (isTag(term, 'v') && term[1] === name) { whole = true; return term; }
    if (['l', 'a', 'd', 'w'].includes(term[0]) && term[1] === name) return term;
    return term.map(part => Array.isArray(part) ? replace(part) : part && typeof part === 'object' ? Object.fromEntries(Object.entries(part).map(([key, value]) => [key, Array.isArray(value) ? value.map(replace) : value])) : part);
  };
  const replaced = replace(body);
  return whole ? { names: [name], body } : { names, body: replaced };
}

/** Coercions and packaging: the reader sees the element itself. */
const transparent = new Set(['Subtype.val', 'NNReal.toReal', 'ENNReal.ofNNReal', 'Real.toEReal', 'ENNReal.toEReal', 'EReal.coe_ennreal', 'Nat.cast', 'Int.cast', 'Rat.cast', 'IntCast.intCast', 'NatCast.natCast', 'Complex.ofReal', 'MeasureTheory.AEEqFun.cast', 'MeasureTheory.ProbabilityMeasure.toMeasure', 'MeasureTheory.FiniteMeasure.toMeasure', 'DFunLike.coe', 'ContinuousMap.toFun', 'ContinuousMap.mk', 'Matrix.of', 'ULift.up', 'ULift.down', 'OnePoint.some', 'WithTop.some', 'Set.inclusion']);

/** Replace a variable by a term. */
function substitute(term, name, value) {
  if (!Array.isArray(term)) return term;
  if (isTag(term, 'v') && term[1] === name) return value;
  if (['l', 'a', 'd', 'w'].includes(term[0]) && term[1] === name) return term;
  return term.map(part => Array.isArray(part) ? substitute(part, name, value) : part);
}

export function createVerbaliser({ records, notation, isLibrary }) {
  /** Arguments that a template leaves out: name of the constant → positions. */
  const omitted = new Map();
  function checkOmitted(name, entry, template, args) {
    const shown = new Set([...template.matchAll(/\{(\d+)/g)].map(match => Number(match[1])));
    args.forEach((argument, index) => {
      if (isProof(argument) || shown.has(index) || entry.omits?.includes(index)) return;
      if (!omitted.has(name)) omitted.set(name, new Set());
      omitted.get(name).add(index);
    });
  }
  /** While a wording is checked: how often each variable has been written. */
  let rendered = null;
  /** Templates of the project come first, then the shared ones. */
  function entryOf(term) {
    const own = notation.get(term[1]);
    if (own) return own;
    const entry = phrases[term[1]];
    if (!entry) return null;
    const special = entry.on?.[details(term).y];
    return special ? { ...entry, words: undefined, ...special } : entry;
  }

  const isProposition = term => {
    if (['i', 'a'].includes(term?.[0])) return true;
    if (!isTag(term, 'c')) return false;
    if (['And', 'Or', 'Iff', 'Exists', 'ExistsUnique', 'Filter.Eventually', 'Filter.Frequently', 'Filter.Tendsto', 'Filter.EventuallyEq', 'Filter.EventuallyLE', 'Not', 'True', 'False'].includes(term[1])) return true;
    const entry = entryOf(term);
    return Boolean(entry?.words || entry?.prop) || Boolean(records.get(term[1])?.outline);
  };

  const parenthesise = ({ tex, prec }, least) => prec < least ? `(${tex})` : tex;
  const math = (term, least = weakest) => parenthesise(tex(term), least);
  /** A sentence inside a formula. */
  const inFormula = sentence => `\\text{${sentence.replace(/\$([^$]*)\$/g, '\\($1\\)')}}`;
  /** Arguments separated by commas. A single pair (a,b) is written as two arguments. */
  const list = terms => {
    const shown = terms.filter(term => !isProof(term));
    return (shown.length === 1 && isConstant(shown[0], 'Prod.mk') ? tuple(shown[0][2]) : shown).map(term => math(term)).join(',');
  };

  /** `f(x,y)`. An application of an application is `f(x)(y)`. */
  function apply(head, args) {
    const shown = list(args);
    if (!shown) return head;
    return { tex: `${parenthesise(head, application)}(${shown})`, prec: application };
  }

  /** The variable and the value of a function, also of one that is not written as x ↦ e. */
  let fresh = 0;
  function abstraction(term) {
    if (isTag(term, 'l')) return { name: term[1], type: term[2], body: term[3] };
    const name = ['i', 'j', 'k'][fresh++ % 3];
    return { name, type: null, body: ['@', term, [['v', name]]] };
  }

  function binder({ name, type }) {
    if (!type) return variable(name);
    if (isProposition(type)) return sentenceOrMath(type);
    return isTag(type, 'c') && ['Set.Elem', 'Fin'].includes(type[1]) ? `${variable(name)}\\in ${math(type, 36)}` : variable(name);
  }
  const sentenceOrMath = term => { const s = words(term); const only = s.match(/^\$([^$]*)\$$/); return only ? only[1] : inFormula(s); };

  function fill(template, args, hidden = [], mode) {
    return template.replace(/\{(h?)(\d+)(\|x|\|body)?(?::(\d+))?(!)?\}/g, (_, h, index, part, least, sentence) => {
      const term = (h ? hidden : args)[Number(index)];
      if (term === undefined) return '\\ast';
      if (sentence) return words(term);
      let out;
      if (part) {
        const f = abstraction(term);
        out = part === '|x' ? binder(f) : math(f.body, Number(least ?? 0));
      } else out = math(term, Number(least ?? 0));
      return mode === 'words' && !insideFormula(template, _) ? `$${out}$` : out;
    });
  }
  /** Whether a placeholder of a sentence already stands between dollar signs. */
  const insideFormula = (template, placeholder) => template.slice(0, template.indexOf(placeholder)).split('$').length % 2 === 0;

  /** Integration variable and measure: `dx` for Lebesgue measure and `μ(dx)` otherwise. */
  function differential(measure, name) {
    const x = variable(name);
    if (isConstant(measure, 'MeasureTheory.MeasureSpace.volume')) return { over: '', d: `d${x}` };
    if (isConstant(measure, 'MeasureTheory.Measure.restrict')) return { over: `_{${math(measure[2][1])}}`, d: differential(measure[2][0], name).d };
    return { over: '', d: `${math(measure, application)}(d${x})` };
  }

  const special = {
    'MeasureTheory.integral': ([measure, f]) => integral(measure, f),
    'MeasureTheory.lintegral': ([measure, f]) => integral(measure, f),
    'intervalIntegral': ([f, a, b, measure]) => { const g = abstraction(f); return { tex: `\\int_{${math(a)}}^{${math(b)}}${math(g.body, 66)}\\,${differential(measure, g.name).d}`, prec: 66 }; },
    'Prod.fst': ([p]) => projection(p, '1'), 'Prod.snd': ([p]) => projection(p, '2'),
    'Prod.mk': args => ({ tex: `(${tuple(args).map(term => math(term)).join(',')})`, prec: atom }),
    'Matrix.vecCons': args => ({ tex: `(${vector(args).map(term => math(term)).join(',')})`, prec: atom }),
    'Fin.cons': args => ({ tex: `(${sequence(['c', 'Fin.cons', args]).map(term => math(term)).join(',')})`, prec: atom }),
    'Fin.snoc': args => ({ tex: `(${sequence(['c', 'Fin.snoc', args]).map(term => math(term)).join(',')})`, prec: atom }),
    'Fin': ([n]) => ({ tex: `\\{0,\\dots,${predecessor(n)}\\}`, prec: atom }),
    'Finset.range': ([n]) => ({ tex: `\\{0,\\dots,${predecessor(n)}\\}`, prec: atom }),
    'Set.indicator': ([set, f, x]) => {
      if (x === undefined) return { tex: `\\mathbf 1_{${math(set)}}\\,${math(f, 91)}`, prec: 80 };
      const value = isTag(f, 'l') ? substitute(f[3], f[1], x) : ['@', f, [x]], one = `\\mathbf 1_{${math(set)}}(${list([x])})`;
      return isTag(value, 'n') && value[1] === '1' ? { tex: one, prec: application } : { tex: `${one}\\,${math(value, 71)}`, prec: 70 };
    },
    'ite': args => cases(args), 'dite': args => cases([args[0], ...args.slice(1).map(branch => abstraction(branch).body)]),
    'setOf': ([p]) => comprehension(p), 'Set.ofPred': ([p]) => comprehension(p),
    'Subtype': ([p]) => comprehension(p),
    'Set.univ': (_, type) => ({ tex: phrases[type]?.math?.includes('{') === false ? phrases[type].math : '\\text{(whole space)}', prec: atom }),
    'inferInstance': () => ({ tex: '\\text{the standard one}', prec: atom }),
    'Finset.sum': ([set, f]) => bigOperator('sum', set, f, 66), 'Finset.prod': ([set, f]) => bigOperator('prod', set, f, 70),
    'MeasurableSpace.comap': ([f, m]) => ({ tex: isConstant(m, 'inferInstance', 'borel') || !m ? `\\sigma(${math(f)})` : `${math(f, 96)}^{-1}(${math(m)})`, prec: atom }),
    'HMul.hMul': ([a, b]) => { const right = math(b, 71); return { tex: `${math(a, 70)}${/^[\d]/.test(right) ? '\\cdot ' : '\\,'}${right}`, prec: 70 }; },
  };
  const specialArity = { 'MeasureTheory.integral': 2, 'MeasureTheory.lintegral': 2, intervalIntegral: 4, 'Prod.fst': 1, 'Prod.snd': 1, 'Prod.mk': 2, 'Matrix.vecCons': 2, 'Fin.cons': 2, 'Fin.snoc': 2, Fin: 1, 'Finset.range': 1, 'Set.indicator': 3, ite: 3, dite: 3, setOf: 1, 'Set.ofPred': 1, Subtype: 1, 'Finset.sum': 2, 'Finset.prod': 2, 'MeasurableSpace.comap': 2, 'HMul.hMul': 2, 'Set.univ': 0, inferInstance: 0 };
  /** `q.2.1` is written $q_{2,1}$. */
  function projection(point, place) {
    if (point === undefined) return { tex: `{\\mathrm{pr}_${place}}`, prec: atom };
    let name = place, inner = point;
    while (isConstant(inner, 'Prod.fst', 'Prod.snd') && inner[2].length === 1) { name = `${inner[1] === 'Prod.fst' ? '1' : '2'}_${name}`; inner = inner[2][0]; }
    return isTag(inner, 'v') ? tex(['v', `${inner[1]}_${name}`]) : { tex: `{${math(point, 96)}}_${place}`, prec: 95 };
  }
  const tuple = ([a, b]) => isConstant(b, 'Prod.mk') ? [a, ...tuple(b[2])] : [a, b];
  const sequence = term => isConstant(term, 'Fin.cons') ? [term[2][0], ...sequence(term[2][1])] : isConstant(term, 'Fin.snoc') ? [...sequence(term[2][0]), term[2][1]] : [term];
  /** n - 1, simplified when n has the form k + 2. */
  function predecessor(n) {
    if (isTag(n, 'n')) return String(Math.max(0, Number(n[1]) - 1));
    if (isConstant(n, 'HAdd.hAdd') && isTag(n[2][1], 'n')) { const m = Number(n[2][1][1]) - 1; return m ? `${math(n[2][0], 65)}+${m}` : math(n[2][0]); }
    return `${math(n, 65)}-1`;
  }
  const vector = ([a, b]) => isConstant(b, 'Matrix.vecCons') ? [a, ...vector(b[2])] : isConstant(b, 'Matrix.vecEmpty') ? [a] : [a, b];
  function integral(measure, f) {
    const g = abstraction(f), { over, d } = differential(measure, g.name);
    return { tex: `\\int${over || ' '}${math(g.body, 66)}\\,${d}`, prec: 66 };
  }
  function bigOperator(symbol, set, f, prec) {
    const g = abstraction(f), all = isConstant(set, 'Finset.univ');
    return { tex: `\\${symbol}_{${all ? binder(g) : `${variable(g.name)}\\in ${math(set, 51)}`}}${math(g.body, 70)}`, prec };
  }
  function cases([condition, yes, no]) {
    return { tex: `\\begin{cases}${math(yes)}&\\text{if }${sentenceOrMath(condition)}\\\\${math(no)}&\\text{otherwise}\\end{cases}`, prec: atom };
  }
  function comprehension(p) {
    const { name, type, body } = abstraction(p);
    // A subset coerced to a type is the subset itself.
    if (isConstant(body, 'Membership.mem') && isTag(body[2][1], 'v') && body[2][1][1] === name) return tex(body[2][0]);
    const point = withCoordinates(name, type, body), shown = point.names.length > 1 ? `(${point.names.map(variable).join(',')})` : variable(name);
    return { tex: `\\{${shown}${type ? `\\in ${math(type, 35)}` : ''}:${sentenceOrMath(point.body)}\\}`, prec: atom };
  }

  function tex(term) {
    if (isProof(term)) return { tex: '\\ast', prec: atom };
    if (!Array.isArray(term)) return { tex: '\\ast', prec: atom };
    const [tag] = term;
    switch (tag) {
      case 'v': if (rendered) rendered.set(base(term[1]), (rendered.get(base(term[1])) ?? 0) + 1); return { tex: variable(term[1]), prec: atom };
      case 'n': return { tex: /^\d+$/.test(term[1]) ? term[1] : `\\text{${term[1]}}`, prec: atom };
      case 's': return { tex: term[1] === 'Prop' ? '\\{\\text{true},\\text{false}\\}' : '\\{\\text{sets}\\}', prec: atom };
      case 'l': {
        let body = term; const names = [];
        while (isTag(body, 'l')) { const point = withCoordinates(body[1], body[2], body[3]); names.push(point.names.length > 1 ? `(${point.names.map(variable).join(',')})` : variable(body[1])); body = point.body; }
        return { tex: `${names.length > 1 ? `(${names.join(',')})` : names[0]}\\mapsto ${isProposition(body) ? sentenceOrMath(body) : math(body)}`, prec: 5 };
      }
      case 'f': return { tex: `${math(term[1], 26)}\\to ${math(term[2], 25)}`, prec: 25 };
      case 'd': return { tex: `\\prod_{${variable(term[1])}\\in ${math(term[2], 36)}}${math(term[3], 70)}`, prec: 60 };
      case 'w': return isProof(term[2]) ? tex(term[3]) : { tex: `${math(term[3])}\\text{ with }${variable(term[1])}=${math(term[2])}`, prec: 5 };
      case 'j': return { tex: `${math(term[3], application)}.${operator(term[2])}`, prec: application };
      case 'i': case 'a': return { tex: inFormula(words(term)), prec: 10 };
      case '@': {
        // (x ↦ e)(a) is e with a in place of x.
        let [, head, args] = term;
        while (isTag(head, 'l') && args.length) { head = substitute(head[3], head[1], args[0]); args = args.slice(1); }
        return args.length ? apply(tex(head), args) : tex(head);
      }
      case 'c': return constant(term);
      default: return { tex: '\\dots', prec: atom };
    }
  }

  /** How many arguments the declared type of a constant has a place for. The others are applied to its value. */
  function arityOf(name, args) {
    const record = records.get(name);
    if (!record) return args.length;
    return (record.params ?? []).filter(parameter => !parameter.k).length || 0;
  }

  function constant(term) {
    const [, name, args] = term, extra = details(term);
    if (transparent.has(name) && !args.length) return { tex: '\\mathrm{incl}', prec: atom };
    if (transparent.has(name)) {
      const [first, ...rest] = args;
      return rest.length ? apply(tex(first), rest) : tex(first);
    }
    const arity = Math.min(args.length, arityOf(name, args));
    let own = args.slice(0, arity || args.length), rest = arity ? args.slice(arity) : [];
    if (special[name] && !notation.has(name)) {
      // Further arguments go to the value, as in (a,b,c)(i).
      const count = specialArity[name] ?? own.length, out = special[name](own.slice(0, count), extra.y), more = [...own.slice(count), ...rest];
      return more.length ? apply(out, more) : out;
    }
    if (['And', 'Or', 'Iff', 'Exists', 'ExistsUnique', 'Not', 'True', 'False'].includes(name) || name.startsWith('Filter.') && isProposition(term)) return { tex: inFormula(words(term)), prec: 10 };
    const entry = entryOf(term);
    // The value of a constant can be a function. Arguments after the last one in the template go to that value.
    const last = entry?.math ? Math.max(-1, ...[...entry.math.matchAll(/\{(\d+)/g)].map(match => Number(match[1])), ...(entry.omits ?? [])) : -1;
    if (last >= 0 && own.length > last + 1) { rest = [...own.slice(last + 1), ...rest]; own = own.slice(0, last + 1); }
    let head;
    if (entry?.math && !missing(entry.math, own)) checkOmitted(name, entry, entry.math, own);
    if (entry?.math && !missing(entry.math, own)) head = { tex: fill(entry.math, own, extra.h), prec: entry.prec ?? atom };
    else if (entry?.words && !missing(entry.words, own)) return { tex: inFormula(words(term)), prec: 10 };
    else {
      const record = records.get(name);
      // The standard structures of the library have generated names.
      const structure = record?.kind === 'instance' && !own.length && lastName(name).match(/MeasurableSpace|TopologicalSpace/)?.[0];
      if (structure && !name.startsWith('_') && isLibrary(record)) return { tex: `\\text{standard ${structure === 'MeasurableSpace' ? 'σ-algebra' : 'topology'}}`, prec: atom };
      const [self, ...others] = own;
      if (record?.kind === 'field' && record.params?.[record.params.length - 1]?.n === 'self' || record?.kind === 'field' && self !== undefined) {
        head = apply({ tex: `${math(self, application)}.${operator(name)}`, prec: application }, others);
      } else {
        const hidden = (extra.h ?? []).filter(entry => !isProof(entry)).map(entry => math(entry)).join(',');
        head = apply({ tex: hidden ? `{${operator(name)}_{${hidden}}}` : operator(name), prec: atom }, own);
      }
    }
    if (extra.s?.length && !entry?.structures) head = { tex: `{${head.tex}}_{[${extra.s.map(entry => math(entry)).join(',')}]}`, prec: head.prec };
    return rest.length ? apply(head, rest) : head;
  }
  /** A template that uses the variable of a function needs that argument. */
  const missing = (template, args) => [...template.matchAll(/\{(\d+)/g)].some(match => args[Number(match[1])] === undefined);

  /* ---------- Sentences ---------- */

  const formula = term => `$${math(term)}$`;

  /** The limit statement "f(x) → L as x → a". */
  function limit([f, from, to]) {
    const g = abstraction(f), x = variable(g.name);
    const towards = filter => isConstant(filter, 'nhds') ? math(filter[2][0]) : isConstant(filter, 'Filter.atTop') ? '\\infty' : isConstant(filter, 'Filter.atBot') ? '-\\infty' : null;
    const target = towards(to);
    let source = towards(from), side = '';
    if (isConstant(from, 'nhdsWithin')) { source = math(from[2][0]); side = ` within $${math(from[2][1])}$`; }
    if (target === null || source === null) return `$${math(f)}$ maps the filter $${math(from)}$ to $${math(to)}$`;
    return `$${math(g.body, 26)}\\to ${target}$ as $${x}\\to ${source}$${side}`;
  }

  /** "a measure $μ$", but "$x∈ℝ$". */
  const withArticle = what => /^[a-z]/i.test(what) ? `${/^[aeio]/i.test(what) ? 'an' : 'a'} ${what}` : what;

  function quantified(kind, f, filter) {
    const g = abstraction(f), what = describe([{ name: g.name, type: g.type }]);
    if (kind === 'exists') return `there exists ${withArticle(what)} such that ${words(g.body)}`;
    if (kind === 'unique') return `there is exactly one ${what} such that ${words(g.body)}`;
    if (isConstant(filter, 'MeasureTheory.ae')) return `for $${math(filter[2][0])}$-almost every ${what}, ${words(g.body)}`;
    return `eventually, for $${variable(g.name)}$ along $${math(filter)}$, ${words(g.body)}`;
  }

  function words(term) {
    if (isTag(term, 'i')) return `if ${words(term[1])}, then ${words(term[2])}`;
    if (isTag(term, 'a')) return isProposition(term[2]) ? `if ${words(term[2])}, then ${words(term[3])}` : `for every ${describe([{ name: term[1], type: term[2] }])}, ${words(term[3])}`;
    if (isTag(term, 'w')) return isProof(term[2]) ? words(term[3]) : `with $${variable(term[1])}=${math(term[2])}$, ${words(term[3])}`;
    if (isTag(term, 'l')) return words(term[3]);
    if (isTag(term, 'c')) {
      const [, name, args] = term;
      switch (name) {
        case 'And': return `${words(args[0])}, and ${words(args[1])}`;
        case 'Or': return `${words(args[0])}, or ${words(args[1])}`;
        case 'Iff': return `${words(args[0])} if and only if ${words(args[1])}`;
        case 'Exists': return quantified('exists', args[0]);
        case 'ExistsUnique': return quantified('unique', args[0]);
        case 'Filter.Eventually': return quantified('eventually', args[0], args[1]);
        case 'Filter.Tendsto': return limit(args);
        case 'True': return 'true'; case 'False': return 'false';
        case 'Filter.EventuallyEq': case 'Filter.EventuallyLE': {
          const sign = name.endsWith('Eq') ? '=' : '\\le ';
          const [filter, f, g] = args;
          const where = isConstant(filter, 'MeasureTheory.ae') ? `$${math(filter[2][0])}$-almost everywhere` : `eventually along $${math(filter)}$`;
          if (isTag(f, 'l') && isTag(g, 'l') && f[1] === g[1]) return `$${math(f[3], 51)}${sign}${math(g[3], 51)}$ for ${isConstant(filter, 'MeasureTheory.ae') ? `$${math(filter[2][0])}$-almost every` : 'eventually every'} $${variable(f[1])}$`;
          return `$${math(f, 51)}${sign}${math(g, 51)}$ holds ${where}`;
        }
      }
      const entry = entryOf(term), extra = details(term);
      const structures = extra.s?.length ? ` with respect to ${extra.s.map(formula).join(' and ')}` : '';
      if (name === 'Pairwise' && isConstant(args[0], 'Function.onFun') && isConstant(args[0][2][0], 'Disjoint')) return `the sets ${formula(args[0][2][1])} are pairwise disjoint`;
      const complete = entry?.words && !missing(entry.words, args);
      if (complete) checkOmitted(name, entry, entry.words, args);
      if (complete) return fill(entry.words, args, extra.h, 'words') + (entry.structures ? '' : structures);
      if (!entry?.math && records.get(name)?.outline) return `$${math(term)}$ holds`;
    }
    return formula(term);
  }

  /* ---------- Objects ---------- */

  /** What an element of a type is, such as "a measure on $X$", or null. */
  function noun(type) {
    if (isTag(type, 's')) return type[1] === 'Type' ? 'set' : 'statement';
    if (!isTag(type, 'c')) return null;
    const entry = entryOf(type);
    if (entry?.noun) checkOmitted(type[1], entry, entry.noun, type[2]);
    return entry?.noun ? fill(entry.noun, type[2], details(type).h, 'words') : null;
  }
  /** `A → B → C`, a function of two variables, is written $A\\times B\\to C$. */
  function arrow(type) {
    const from = [];
    while (isTag(type, 'f')) { from.push(math(type[1], 36)); type = type[2]; }
    return `${from.join('\\times ')}\\to ${math(type, 26)}`;
  }
  /** Variables with their types: "$s,t\in\mathbb R$" or "measure $\mu$ on $X$". */
  function describe(variables) {
    const groups = [];
    for (const entry of variables) {
      const key = JSON.stringify(entry.type);
      if (groups.at(-1)?.key === key) groups.at(-1).names.push(entry.name);
      else groups.push({ key, type: entry.type, names: [entry.name] });
    }
    return groups.map(({ type, names }) => {
      const shown = names.map(variable).join(',');
      if (!type) return `$${shown}$`;
      if (isTag(type, 'f')) return `$${shown}\\colon ${arrow(type)}$`;
      const what = noun(type);
      if (what) {
        const [, head, tail] = what.match(/^(.*?)((?: (?:on|from|of|over|indexed|with)\b.*)?)$/);
        const plural = names.length === 1 ? head : head.endsWith('y') ? `${head.slice(0, -1)}ies` : `${head}s`;
        return `${plural} $${shown}$${tail}`;
      }
      return `$${shown}\\in ${math(type, 26)}$`;
    }).join(', ');
  }
  const typeWords = type => { if (isTag(type, 'f')) return `function $${arrow(type)}$`; const what = noun(type); return what ? what : `element of $${math(type)}$`; };

  /* ---------- Completeness ---------- */

  const base = name => name.replace(/(_\d+)+$/, '');
  /** How often each variable occurs in a term, apart from proofs, the types of bound variables and what a
      template leaves out by design. */
  function occurrences(term, counts = new Map()) {
    if (!Array.isArray(term)) return counts;
    const [tag] = term;
    if (tag === '@' && isTag(term[1], 'l') && term[2].length) {
      const [, head, [first, ...others]] = term, value = substitute(head[3], head[1], first);
      return occurrences(others.length ? ['@', value, others] : value, counts);
    }
    if (isConstant(term, 'Set.indicator') && term[2].length === 3 && isTag(term[2][1], 'l')) {
      occurrences(term[2][0], counts); occurrences(term[2][2], counts);
      const value = substitute(term[2][1][3], term[2][1][1], term[2][2]);
      return isTag(value, 'n') ? counts : occurrences(value, counts);
    }
    if (isConstant(term, 'MeasurableSpace.comap') && isConstant(term[2][1], 'inferInstance', 'borel')) return occurrences(term[2][0], counts);
    if (tag === 'v') counts.set(base(term[1]), (counts.get(base(term[1])) ?? 0) + 1);
    else if (tag === 'l') occurrences(term[3], counts);
    else if (tag === 'c' && ['Subtype', 'setOf', 'Set.ofPred'].includes(term[1]) && isConstant(term[2][0]?.[3], 'Membership.mem') && isTag(term[2][0][3][2][1], 'v') && term[2][0][3][2][1][1] === term[2][0][1]) occurrences(term[2][0][3][2][0], counts);
    else if (tag === 'c') {
      const omits = entryOf(term)?.omits ?? [];
      term[2].forEach((argument, index) => { if (!omits.includes(index)) occurrences(argument, counts); });
    } else if (tag === 'j') occurrences(term[3], counts);
    else if (tag === 'w') { if (!isProof(term[2])) occurrences(term[2], counts); occurrences(term[3], counts); }
    else for (const part of term.slice(1)) if (Array.isArray(part)) part.every(Array.isArray) && typeof part[0] !== 'string' ? part.forEach(entry => occurrences(entry, counts)) : occurrences(part, counts);
    return counts;
  }
  /** Variables that occur less often in the wording of a term than in the term itself. */
  function lost(term) {
    rendered = new Map();
    isProposition(term) ? words(term) : math(term);
    const shown = rendered;
    rendered = null;
    return [...occurrences(term)].filter(([name, count]) => (shown.get(name) ?? 0) < count).map(([name]) => name);
  }

  return { lost, omitted, withArticle, sentenceOrMath, math, words, describe, typeWords, isProposition, formula };
}
