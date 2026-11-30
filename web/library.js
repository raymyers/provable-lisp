// The definitions a Canon file sees, for the editor's browser: the file's
// own top-level declarations, Base's (src/canon/base.canon, which every file
// sees) and the built-in types, constructors, operators and forms
// (guides/base.md, cannon-lisp-core.md). Read from the source text, so that
// they are listed while the file does not check yet; the checker's own
// reading is the one that counts.
//
// An entry: {kind, name, sig, doc, src, from, to, group, parent?, of?}
//   kind  'type' | 'constructor' | 'alias' | 'function' | 'theorem' | 'interface' | 'method' | 'impl' | 'operator' | 'form'
//   sig   one line: a function's parameters and result, a theorem's statement, a type's constructors
//   doc   the comment lines just above its form (or a built-in's description)
//   src   its form's text (null for a built-in); from/to: its offsets in its text
//   group 'file' | 'base' | 'builtin'
//   of    the def a theorem is about: the head of its conclusion's left side (as `(rules f)` finds it)

import { readAll } from './forms.js';
import { flat } from './render.js';

const atom = (x) => (x?.kind === 'atom' ? x.text : null);
const src = (text, f) => text.slice(f.start, f.end);
const one = (text, f) => (f ? flat(src(text, f)) : '');

/** The comment lines right above offset `start` of `text` (no blank line between), without their `;`. */
export function docAbove(text, start) {
  const lines = text.slice(0, start).split('\n');
  lines.pop(); // (the form's own line, up to the form)
  const doc = [];
  while (lines.length && /^\s*;/.test(lines[lines.length - 1])) doc.unshift(lines.pop().replace(/^\s*;+ ?/, ''));
  return doc.join('\n').trim();
}

/** A parameter list `((x Nat) (f (-> A B)))` as `(x Nat) (f (-> A B))`. */
const params = (text, f) => (f?.kind === 'list' ? f.items.map((p) => one(text, p)).join(' ') : '');

/** The def a theorem is about: its conclusion's left side's head, under `implies` and `=`. */
function about(text, stmt) {
  let c = stmt;
  while (c?.kind === 'list' && atom(c.items[0]) === 'implies') c = c.items[2];
  if (c?.kind === 'list' && atom(c.items[0]) === '=') c = c.items[1];
  return c?.kind === 'list' ? atom(c.items[0]) : null;
}

/** The declarations of `text` (group: 'file' or 'base'), in source order; a `mutual` group's members each on their own. */
export function declarations(text, group = 'file') {
  let forms;
  try { forms = readAll(text); } catch { return []; }
  const out = [];
  const add = (f, outer) => {
    if (f.kind !== 'list') return;
    const head = atom(f.items[0]);
    const doc = docAbove(text, outer.start);
    const base = { group, src: src(text, f), from: f.start, to: f.end, doc };
    const xs = f.items;
    if (head === 'mutual') { xs.slice(1).forEach((m) => add(m, m === xs[1] ? outer : m)); return; }
    if (head === 'defun') {
      const name = atom(xs[1]);
      // (a :measure, or other keywords, may come between the result type and the body)
      out.push({ ...base, kind: 'function', name, sig: `(${name} ${params(text, xs[2])}) → ${one(text, xs[3])}`.replace(/ \)/, ')') });
    } else if (head === 'deftype') {
      const pat = xs[1];
      const name = atom(pat) ?? atom(pat?.items?.[0]);
      const ctors = xs.slice(2);
      out.push({ ...base, kind: 'type', name, sig: `${one(text, pat)} = ${ctors.map((c) => one(text, c)).join(' | ')}` });
      for (const c of ctors) {
        const cn = atom(c) ?? atom(c.items?.[0]);
        const fields = c.kind === 'list' ? c.items.slice(1).map((x) => one(text, x)).join(' ') : '';
        out.push({ ...base, kind: 'constructor', name: cn, parent: name, sig: fields ? `(${cn} ${fields}) : ${one(text, pat)}` : `${cn} : ${one(text, pat)}`, doc: '' });
      }
    } else if (head === 'defalias') {
      const pat = xs[1];
      out.push({ ...base, kind: 'alias', name: atom(pat) ?? atom(pat?.items?.[0]), sig: `${one(text, pat)} = ${one(text, xs[2])}` });
    } else if (head === 'defthm') {
      const name = atom(xs[1]);
      out.push({ ...base, kind: 'theorem', name, sig: one(text, xs[3]), vars: params(text, xs[2]), of: about(text, xs[3]) });
    } else if (head === 'definterface') {
      const pat = xs[1];
      const name = atom(pat) ?? atom(pat?.items?.[0]);
      out.push({ ...base, kind: 'interface', name, sig: one(text, pat) });
      for (const m of xs.slice(2)) {
        if (m.kind !== 'list') continue;
        const mh = atom(m.items[0]);
        if (mh === 'defprop') out.push({ ...base, kind: 'theorem', name: `${name}.${atom(m.items[1])}`, parent: name, sig: one(text, m.items[3]), vars: params(text, m.items[2]), doc: 'A law of the interface: each impl must satisfy it.' });
        else out.push({ ...base, kind: 'method', name: mh, parent: name, sig: `(${mh} ${params(text, m.items[1])}) → ${one(text, m.items[2])}`, doc: `A method of ${name}.` });
      }
    } else if (head === 'defimpl') {
      out.push({ ...base, kind: 'impl', name: atom(xs[1]), sig: one(text, xs[2]) });
    }
  };
  for (const f of forms) add(f, f);
  return out;
}

// The built-ins (guides/base.md, and the forms of cannon-lisp-core.md).
const B = (kind, name, sig, doc) => ({ kind, name, sig, doc, src: null, group: 'builtin' });
export const BUILTINS = [
  B('type', 'Nat', 'Nat = 0 | 1 | 2 | …', 'Natural numbers, unbounded. Subtraction truncates at 0.'),
  B('type', 'Int', 'Int = … | -1 | 0 | 1 | …', 'Integers, unbounded. No implicit conversion to or from Nat.'),
  B('type', 'Bool', 'Bool = true | false', ''),
  B('type', 'String', 'String = "text"', 'Literals and = only, for now. Proofs can use literals of characters with codes 0 to 255.'),
  B('type', 'Unit', 'Unit = unit', ''),
  B('type', 'List', '(List A) = nil | (cons (head A) (tail (List A)))', '(list 1 2 3) builds one.'),
  B('constructor', 'nil', 'nil : (List A)', 'The empty list.'),
  B('constructor', 'cons', '(cons (head A) (tail (List A))) : (List A)', ''),
  B('type', 'Maybe', '(Maybe A) = none | (some (value A))', 'What partial operations return.'),
  B('constructor', 'none', 'none : (Maybe A)', ''),
  B('constructor', 'some', '(some (value A)) : (Maybe A)', ''),
  B('type', 'IO', '(IO A)', 'Actions; see canon guide io.'),
  B('type', '->', '(-> A B C)', 'The type of a function parameter: a def name or a (fn ...) lambda, given at compile time.'),
  B('operator', '+', '(+ a b ...) → Nat or Int', ''),
  B('operator', '*', '(* a b ...) → Nat or Int', ''),
  B('operator', '-', '(- a b) → Nat or Int', 'At Nat, 0 when b > a.'),
  B('operator', '/', '(/ a b) → Nat or Int', 'Rounds toward negative infinity. (/ a 0) is 0.'),
  B('operator', '%', '(% a b) → Nat or Int', 'a - b*(a/b). (% a 0) is a.'),
  B('operator', '<', '(< a b) → Bool', 'Also <=, >, >=.'),
  B('operator', '<=', '(<= a b) → Bool', ''),
  B('operator', '>', '(> a b) → Bool', ''),
  B('operator', '>=', '(>= a b) → Bool', ''),
  B('operator', '=', '(= a b) → Bool', 'Structural equality at every type.'),
  B('operator', 'and', '(and a ...) → Bool', ''),
  B('operator', 'or', '(or a ...) → Bool', ''),
  B('operator', 'not', '(not a) → Bool', ''),
  B('operator', 'implies', '(implies a b) → Bool', ''),
  B('operator', '??', '(?? m d) → A', 'The x of (some x), else d.'),
  B('operator', 'size', '(size x) → Nat', 'Counts constructors, at every type; numbers, Bools and strings count 0.'),
  B('operator', 'print', '(print x) → (IO Unit)', 'Prints a value, or a string without quotes. Only in IO defs.'),
  B('form', 'match', '(match e (pattern body) ...)', 'Must be exhaustive; patterns nest, with _ as a wildcard.'),
  B('form', 'if', '(if c a b)', ''),
  B('form', 'let', '(let ((x e) ...) body)', ''),
  B('form', 'fn', '(fn (x ...) body)', 'A lambda, passed for a function parameter.'),
  B('form', 'list', '(list a b ...) → (List A)', ''),
];

/** Every definition `text` sees: its own, Base's (`baseText`) and the built-ins. */
export function library(text, baseText) {
  return [...declarations(text, 'file'), ...(baseText ? declarations(baseText, 'base') : []), ...BUILTINS];
}

/**
 * The entries matching `query` (words, each in the name, or else in the
 * signature or doc), names that start with it first, and of `kinds` (a set,
 * or null for all).
 */
export function search(entries, query, kinds = null) {
  const words = query.toLowerCase().split(/\s+/).filter(Boolean);
  const scored = [];
  entries.forEach((e, i) => {
    if (kinds && !kinds.has(e.kind)) return;
    const name = (e.name ?? '').toLowerCase(), rest = `${e.sig} ${e.doc ?? ''} ${e.parent ?? ''}`.toLowerCase();
    let score = 0;
    for (const w of words) {
      if (name === w) score += 4;
      else if (name.startsWith(w)) score += 3;
      else if (name.includes(w)) score += 2;
      else if (rest.includes(w)) score += 1;
      else return;
    }
    scored.push([score, i, e]);
  });
  // (no query: source order; else the best matches first, then source order)
  return scored.sort((a, b) => (words.length ? b[0] - a[0] : 0) || a[1] - b[1]).map(([, , e]) => e);
}

/** The theorems about def `name` (rules whose left side is a call of it), of `entries`. */
export const rulesAbout = (entries, name) => entries.filter((e) => e.kind === 'theorem' && e.of === name);

/** The name at offset `pos` of `text` (a symbol's characters around it), or null. */
export function wordAt(text, pos) {
  const isSym = (c) => c && !/[\s()";]/.test(c);
  let a = pos, b = pos;
  while (a > 0 && isSym(text[a - 1])) a--;
  while (b < text.length && isSym(text[b])) b++;
  return a < b ? text.slice(a, b) : null;
}
