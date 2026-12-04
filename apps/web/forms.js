// A small s-expression reader with source positions, for the editor: the
// top-level forms of a Provable Lisp file and their names, and the items of the
// lines `provable check` prints. (provable's own reader is the one that counts.)

/** Read `text`: [{start, end, kind: 'list'|'atom'|'str', text?, items?}], or throws {pos, message}. */
export function readAll(text, sink) {
  let i = 0;
  const skip = () => {
    for (;;) {
      while (i < text.length && /\s/.test(text[i])) i++;
      if (text[i] === ';') { while (i < text.length && text[i] !== '\n') i++; continue; }
      return;
    }
  };
  const one = () => {
    skip();
    const start = i;
    const c = text[i];
    if (c === '(') {
      i++;
      const items = [];
      for (;;) {
        skip();
        if (i >= text.length) throw { pos: start, message: 'unclosed (' };
        if (text[i] === ')') { i++; return { kind: 'list', start, end: i, items }; }
        items.push(one());
      }
    }
    if (c === ')') { i++; throw { pos: start, message: 'unexpected )' }; }
    if (c === '"') {
      i++;
      while (i < text.length && text[i] !== '"') i += text[i] === '\\' ? 2 : 1;
      if (i >= text.length) throw { pos: start, message: 'unclosed string' };
      i++;
      return { kind: 'str', start, end: i, text: JSON.parse(text.slice(start, i).replace(/\n/g, '\\n')) };
    }
    while (i < text.length && !/[\s()";]/.test(text[i])) i++;
    return { kind: 'atom', start, end: i, text: text.slice(start, i) };
  };
  // (`sink`: the forms read so far are in it when a reading error is thrown)
  const out = sink ?? [];
  // (a `#lang provable-lisp` line before the first form declares the dialect:
  // skipped like a comment, as provable's reader does, so the forms are numbered alike)
  skip();
  if (text.startsWith('#lang', i)) { while (i < text.length && text[i] !== '\n') i++; }
  for (;;) {
    skip();
    if (i >= text.length) return out;
    out.push(one());
  }
}


const atom = (x) => (x?.kind === 'atom' ? x.text : null);

// ---------------------------------------------------------------------------
// The pythonic syntax (ADR 0010): a file whose first line is
// `#lang provable-lisp :syntax pythonic`. Its top-level forms start in the
// first column; provable's messages name its items as sexpr does (rev-append
// for rev_append, defun for fun).

export const isPythonic = (text) => /^#lang[ \t]+\S+[^\n]*:syntax[ \t]+pythonic\b/.test(text);
const PY_HEADS = { fun: 'defun', thm: 'defthm', test: 'deftest', prop: 'defprop', type: 'deftype', alias: 'defalias', const: 'defconstant', interface: 'definterface', impl: 'defimpl', mutual: 'mutual' };
/** A pythonic name as sexpr has it (and provable's messages): `_` is `-`; between backticks it is the sexpr name as it is. */
export const swapName = (v) => (v.startsWith('`') ? v.slice(1, -1) : /\p{L}/u.test(v) ? v.replace(/_/g, '-') : v);
const PY_TOKEN = '(?:`[^`\\n]*`|[^\\s()\\[\\],:"#|`]+)';

/** The lines of pythonic `text` that start outside every bracket: [{start, end, indent}] (end: of the code that follows, up to the next such line). */
function pyLines(text) {
  const out = [];
  let depth = 0;
  let i = text.indexOf('\n') < 0 ? text.length : text.indexOf('\n') + 1; // (after the #lang line)
  while (i < text.length) {
    let j = i;
    while (text[j] === ' ' || text[j] === '\t') j++;
    const d0 = depth;
    let k = j, last = j;
    while (k < text.length && text[k] !== '\n') {
      const c = text[k];
      if (c === '#') { while (k < text.length && text[k] !== '\n') k++; break; }
      if (c === '"') {
        k++;
        while (k < text.length && text[k] !== '"') k += text[k] === '\\' ? 2 : 1;
        k = Math.min(k + 1, text.length);
        last = k;
        continue;
      }
      if (c === '(' || c === '[') depth++;
      else if (c === ')' || c === ']') depth = Math.max(0, depth - 1);
      if (!/\s/.test(c)) last = k + 1;
      k++;
    }
    if (last > j) {
      if (d0 === 0) out.push({ start: j, end: last, indent: j - i });
      else if (out.length) out[out.length - 1].end = last;
    }
    i = k + 1;
  }
  return out;
}
// (a line that goes on with the form above it: a case, an elif, an else)
const pyContinues = (text, l) => text[l.start] === '|' || /^(elif|else)\b/.test(text.slice(l.start, l.start + 5));
/** Groups of `lines`: one from each line indented `indent` that starts an item, to the last line before the next. */
function pyGroups(text, lines, indent) {
  const out = [];
  for (const l of lines) {
    if (l.indent === indent && !pyContinues(text, l)) out.push({ start: l.start, end: l.end, lines: [] });
    else if (out.length) { const g = out[out.length - 1]; g.end = l.end; g.lines.push(l); }
  }
  return out;
}
/** A pythonic form's head and name, as sexpr has them. */
export function pyHead(text, g) {
  const m = new RegExp(`^(${PY_TOKEN})(?:[ \\t]+(${PY_TOKEN}))?`).exec(text.slice(g.start, g.end));
  if (!m) return { head: null, name: null };
  if (PY_HEADS[m[1]] && (m[2] || m[1] === 'mutual')) return { head: PY_HEADS[m[1]], name: m[2] ? swapName(m[2]) : null };
  const arg = new RegExp(`^[ \\t]*\\(\\s*(${PY_TOKEN})`).exec(text.slice(g.start + m[1].length, g.end));
  return { head: swapName(m[1]), name: arg ? swapName(arg[1]) : null };
}
/** The top-level forms of a pythonic text: [{start, end, lines}]. */
export const pyForms = (text) => pyGroups(text, pyLines(text), 0);
function pyItems(text) {
  const items = [];
  pyForms(text).forEach((g, form) => {
    const { head, name } = pyHead(text, g);
    if (head === 'mutual' && g.lines.length) {
      for (const m of pyGroups(text, g.lines, g.lines[0].indent)) { const h = pyHead(text, m); if (h.head) items.push({ ...h, from: m.start, to: m.end, form }); }
    } else if (head) items.push({ name, head, from: g.start, to: g.end, form });
  });
  return items;
}

/** The named items of a file: [{name, head, from, to, form}], members of a `mutual` group each on their own (form: the index of the top-level form). */
export function fileItems(text) {
  // (a pythonic file's reading errors are provable's to report)
  if (isPythonic(text)) return { items: pyItems(text), error: null };
  // (after a reading error: the forms before it, which provable checks too)
  const forms = [];
  let error = null;
  try { readAll(text, forms); } catch (e) { error = e; }
  const items = [];
  const add = (f, form) => {
    const head = atom(f.items?.[0]);
    if (head === 'mutual') { f.items.slice(1).forEach((m) => add(m, form)); return; }
    let name = atom(f.items?.[1]);
    // (deftype (Bind E) ..), (defalias (Map K V) ..): the name is the head of its pattern
    if (!name && f.items?.[1]?.kind === 'list') name = atom(f.items[1].items[0]);
    if (head) items.push({ name, head, from: f.start, to: f.end, form });
  };
  forms.forEach((f, i) => f.kind === 'list' && add(f, i));
  return { items, error };
}

/** Whether the gate's item `name` is item `e`'s: its own, or a measure of its def (`f.measure.1`) or a law or method of its impl (`NatLe.refl`). */
export function ownsItem(e, name) {
  if (!name || !e.name) return false;
  if (e.name === name) return true;
  if (e.head === 'defun') return name.startsWith(`${e.name}.measure.`);
  if (e.head === 'defimpl') return name.startsWith(`${e.name}.`);
  return false;
}

/**
 * The items a line printed while checking form `unit` is noted on, as
 * [{e, named}]: the items it names, and, when it names none of form
 * `unit`'s own, that form's items too (named: false). An error can name a
 * part of the form rather than the form: a constructor that clashes with
 * another type's, an impl's method, the unnamed (in-theory ..). It is still
 * that form's error, and the form must show it. `unit` null: no form (the
 * finished check's lines). `pos`: where the line's :at is in the file, if
 * anywhere; a line that still has no item (an import of a file that is not
 * there, named by the file) goes on the form at `pos`.
 */
export function lineTargets(items, name, unit, pos = null) {
  const named = items.filter((e) => ownsItem(e, name)).map((e) => ({ e, named: true }));
  let out = named;
  if (unit != null && !named.some(({ e }) => e.form === unit)) out = [...named, ...items.filter((e) => e.form === unit).map((e) => ({ e, named: false }))];
  if (!out.length && pos != null) out = items.filter((e) => e.from <= pos && pos < e.to).map((e) => ({ e, named: false }));
  return out;
}

/** One printed line: {head, name, text, children} (children: the gate's results, as {head, name, text}). */
export function parseLine(text) {
  let x;
  try { [x] = readAll(text); } catch { return { head: null, name: null, text, children: [] }; }
  if (x?.kind !== 'list') return { head: null, name: null, text, children: [] };
  const head = atom(x.items[0]);
  const name = atom(x.items[1]);
  const children = head === 'gate' ? x.items.slice(2).filter((c) => c.kind === 'list').map((c) => ({ head: atom(c.items[0]), name: atom(c.items[1]), text: text.slice(c.start, c.end) })) : [];
  const verdict = head === 'gate' || head === 'verdict' ? atom(x.items[x.items.length - 1]) : null;
  return { head, name, text, children, verdict };
}

/** An error line's `:at`: {file?, line, col} (from 1), or null. */
export function errorAt(text) {
  let x;
  try { [x] = readAll(text); } catch { return null; }
  const i = x?.items?.findIndex((y) => y.kind === 'atom' && y.text === ':at') ?? -1;
  const a = i >= 0 ? x.items[i + 1] : null;
  if (a?.kind !== 'list') return null;
  const nums = a.items.filter((y) => y.kind === 'atom').map((y) => Number(y.text));
  const file = a.items[0]?.kind === 'str' ? a.items[0].text : null;
  return nums.length === 2 && nums.every(Number.isInteger) ? { file, line: nums[0], col: nums[1] } : null;
}

/** The end of the expression of `text` that starts at offset `pos` (a list,
 * a string or a token), or of the token there if none starts there. */
export function extentAt(text, pos) {
  if (isPythonic(text)) {
    // (a bracket's list to its close; a name with its arguments, if it has them)
    let i = pos;
    if (text[i] === '"') { i++; while (i < text.length && text[i] !== '"') i += text[i] === '\\' ? 2 : 1; return Math.min(i + 1, text.length); }
    if (text[i] !== '(' && text[i] !== '[') while (i < text.length && !/[\s()\[\],"#|]/.test(text[i]) && !(text[i] === ':' && i > pos && /[\s]|$/.test(text[i + 1] ?? ''))) i++;
    if (text[i] !== '(' && text[i] !== '[') return Math.max(i, pos + 1);
    let depth = 0;
    for (; i < text.length; i++) {
      const c = text[i];
      if (c === '"') { i++; while (i < text.length && text[i] !== '"') i += text[i] === '\\' ? 2 : 1; }
      else if (c === '#') { while (i < text.length && text[i] !== '\n') i++; }
      else if (c === '(' || c === '[') depth++;
      else if ((c === ')' || c === ']') && --depth === 0) return i + 1;
    }
    return text.length;
  }
  let forms;
  try { forms = readAll(text); } catch { forms = null; }
  const find = (xs) => {
    for (const f of xs ?? []) {
      if (f.start === pos) return f;
      if (f.kind === 'list' && f.start < pos && pos < f.end) return find(f.items);
    }
    return null;
  };
  const f = forms && find(forms);
  if (f) return f.end;
  let j = pos;
  while (j < text.length && !/[\s()";]/.test(text[j])) j++;
  return Math.max(j, Math.min(pos + 1, text.length));
}

/** The offset of (line, col) (from 1) in `text`, or null. */
export function offsetOf(text, line, col) {
  let p = 0;
  for (let l = 1; l < line; l++) {
    p = text.indexOf('\n', p);
    if (p < 0) return null;
    p++;
  }
  const end = text.indexOf('\n', p);
  return col >= 1 && p + col - 1 <= (end < 0 ? text.length : end) ? p + col - 1 : null;
}

/** The line and column (from 1) of offset `p` of `text`. */
export function lineColOf(text, p) {
  const before = text.slice(0, p);
  const nl = before.lastIndexOf('\n');
  return { line: before.split('\n').length, col: p - nl };
}

/**
 * Where offset `p` of `oldText` is in `newText`, when the two read alike
 * (a kept form, ADR 0005: only comments and layout differ): the same
 * expression, found by its path of item indices from the top-level form,
 * and the same place in its token. Null when the path is not in `newText`.
 */
export function movePos(oldText, newText, p) {
  if (isPythonic(oldText) || isPythonic(newText)) {
    // (pythonic: the same place in the same form, when the form is written the same)
    const olds = pyForms(oldText), news = pyForms(newText);
    const k = olds.findIndex((f) => f.start <= p && p < f.end);
    const f = olds[k], g = news[k];
    return f && g && oldText.slice(f.start, f.end) === newText.slice(g.start, g.end) ? g.start + (p - f.start) : null;
  }
  let olds, news;
  try { olds = readAll(oldText); news = readAll(newText); } catch { return null; }
  const path = [];
  let xs = olds, delta = null;
  for (;;) {
    const k = xs.findIndex((f) => f.start <= p && p < f.end);
    if (k < 0) return null;
    path.push(k);
    const f = xs[k];
    if (f.start === p || f.kind !== 'list') { delta = p - f.start; break; }
    // (inside a list but before its first item: its parenthesis)
    if (!f.items.some((y) => y.start <= p && p < y.end)) { delta = p - f.start; break; }
    xs = f.items;
  }
  let ys = news, g = null;
  for (const k of path) {
    g = ys?.[k];
    if (!g) return null;
    ys = g.items;
  }
  return delta < g.end - g.start ? g.start + delta : null;
}

/**
 * A printed line with its `:at` (in the checked file: no file name) moved
 * from `oldText`, the text it was printed for, to `newText` ([`movePos`]);
 * the line as it was when it has none, or it cannot be moved.
 */
export function moveAt(text, oldText, newText) {
  if (oldText === newText || !text.includes(':at')) return text;
  let x;
  try { [x] = readAll(text); } catch { return text; }
  const i = x?.items?.findIndex((y) => y.kind === 'atom' && y.text === ':at') ?? -1;
  const a = i >= 0 ? x.items[i + 1] : null;
  if (a?.kind !== 'list' || a.items.length !== 2 || a.items.some((y) => y.kind !== 'atom')) return text;
  const from = offsetOf(oldText, Number(a.items[0].text), Number(a.items[1].text));
  const to = from == null ? null : movePos(oldText, newText, from);
  if (to == null) return text;
  const { line, col } = lineColOf(newText, to);
  return text.slice(0, a.start) + `(${line} ${col})` + text.slice(a.end);
}

/** The `(import "FILE")` forms of `text`: [{file, from, to}] (file: its base name, as an error's :at names it). */
export function importsOf(text) {
  if (isPythonic(text)) {
    return pyForms(text).flatMap((g) => {
      const m = /^import[ \t]*\(\s*("(?:[^"\\]|\\.)*")/.exec(text.slice(g.start, g.end));
      if (!m) return [];
      const from = g.start + m[0].length - m[1].length;
      return [{ file: JSON.parse(m[1]).split('/').pop(), from, to: from + m[1].length }];
    });
  }
  let forms;
  try { forms = readAll(text); } catch { return []; }
  return forms.filter((f) => f.kind === 'list' && atom(f.items[0]) === 'import' && f.items[1]?.kind === 'str')
    .map((f) => ({ file: f.items[1].text.split('/').pop(), from: f.items[1].start, to: f.items[1].end }));
}

/**
 * An error line of the query `(eval EXPR)` with its `:at` in EXPR's own text
 * instead (the lessons evaluate a cell's expression so): on the first line,
 * the column less the length of `prefix`, `(eval `.
 */
export function atInExpression(text, prefix = '(eval ') {
  if (!text.includes(':at')) return text;
  let x;
  try { [x] = readAll(text); } catch { return text; }
  const i = x?.items?.findIndex((y) => y.kind === 'atom' && y.text === ':at') ?? -1;
  const a = i >= 0 ? x.items[i + 1] : null;
  if (a?.kind !== 'list' || a.items.length !== 2 || a.items.some((y) => y.kind !== 'atom')) return text;
  const [line, col] = a.items.map((y) => Number(y.text));
  if (line !== 1 || col <= prefix.length) return text;
  return text.slice(0, a.start) + `(${line} ${col - prefix.length})` + text.slice(a.end);
}
