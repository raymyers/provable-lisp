// Showing Provable Lisp text in the editor's side panel: s-expressions laid out to a
// width (`pretty`), and coloured as the editor colours them (`code`), with
// the same --tok-* variables. Used for what provable printed, query answers and
// the definitions the browser lists.

import { readAll } from './forms.js';

/** A DOM element: `el('div', 'class', 'text')`, then children by `append`. */
export const el = (tag, cls, text) => {
  const d = document.createElement(tag);
  if (cls) d.className = cls;
  if (text != null) d.textContent = text;
  return d;
};

/** One line: the expression with its whitespace collapsed (comments dropped). */
export function flat(text) {
  let forms;
  try { forms = readAll(text); } catch { return text.replace(/\s+/g, ' ').trim(); }
  return forms.map((f) => flatOf(f, text)).join(' ');
}
const flatOf = (f, text) => (f.kind === 'list' ? `(${f.items.map((x) => flatOf(x, text)).join(' ')})` : text.slice(f.start, f.end));

/**
 * `text`'s forms laid out within `width` columns: a list that does not fit
 * on its line puts its head (and a first atom argument, as a name) on the
 * first line and each other item on a line of its own, a keyword with its
 * value; a list whose head is a list (a parameter list, a `:where`) lines its
 * items up under the first.
 */
export function pretty(text, width = 72) {
  let forms;
  try { forms = readAll(text); } catch { return text; }
  return forms.map((f) => pp(f, text, 0, width)).join('\n');
}

function pp(f, text, ind, width) {
  const s = flatOf(f, text);
  if (f.kind !== 'list' || ind + s.length <= width || !f.items.length || (f.items.length < 2 && f.items[0].kind !== 'list')) return s;
  const xs = f.items;
  const lines = [];
  let i = 1, first, sub;
  if (xs[0].kind === 'list') {
    sub = ind + 1;
    first = '(' + pp(xs[0], text, sub, width);
  } else {
    sub = ind + 2;
    first = '(' + flatOf(xs[0], text);
    // (a name after the head stays on its line: (defthm name, (checkpoint name)
    if (xs[1].kind !== 'list' && !xs[1].text?.startsWith(':')) { first += ' ' + flatOf(xs[1], text); i = 2; }
  }
  for (; i < xs.length; i++) {
    const x = xs[i];
    if (x.kind === 'atom' && x.text.startsWith(':') && i + 1 < xs.length) {
      lines.push(' '.repeat(sub) + x.text + ' ' + pp(xs[i + 1], text, sub + x.text.length + 1, width).trimStart());
      i++;
    } else lines.push(' '.repeat(sub) + pp(x, text, sub, width));
  }
  return [first, ...lines].join('\n') + ')';
}

// The words coloured as keywords: the forms' heads.
const KEYWORDS = new Set(['defun', 'defconstant', 'defthm', 'deftype', 'defalias', 'definterface', 'defimpl', 'defprop', 'mutual', 'import', 'in-theory',
  'match', 'get', 'change', 'if', 'let', 'fn', 'implies', 'and', 'or', 'not', 'list', 'enable', 'disable', 'lambda']);

/** `text` as a <code> element (or `tag`) with its tokens coloured (classes tk-*). */
export function code(text, tag = 'code', cls = 'provable') {
  const out = el(tag, cls);
  const re = /(;[^\n]*)|("(?:[^"\\]|\\.)*"?)|([()])|(:[^\s()";]+)|(-?\d+(?![^\s()";]))|([^\s()";]+)|(\s+)/g;
  let m, prevParen = false;
  while ((m = re.exec(text))) {
    const [t, com, str, par, key, num, word] = m;
    let k = null;
    if (com) k = 'com';
    else if (str) k = 'str';
    else if (par) k = 'par';
    else if (key) k = 'key';
    else if (num) k = 'num';
    else if (word && (word === 'true' || word === 'false' || word === 'nil' || word === 'none')) k = 'num';
    else if (word && prevParen && KEYWORDS.has(word)) k = 'kw';
    if (!/^\s+$/.test(t)) prevParen = t === '(';
    if (k) out.append(el('span', `tk-${k}`, t));
    else out.append(t);
  }
  return out;
}

/** `text` pretty-printed and coloured, in a <pre>. */
export function codeBlock(text, width = 72, cls = 'provable') {
  return code(pretty(text, width), 'pre', cls);
}
