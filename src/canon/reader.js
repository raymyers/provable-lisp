// The Canon reader: case-sensitive s-expressions.
// Lists are arrays, symbols are strings, integers are {num: bigint},
// strings are {str}. Every list and atom wrapper remembers where it started
// (`pos`, a character offset) in a side table, for error messages.

export class CanonError extends Error {
  /** `name` is the definition at fault (printed as (error name ...)), `code` a stable code. */
  constructor(name, code, message, extra = []) {
    super(message);
    this.name_ = name;
    this.code = code;
    this.extra = extra;
  }
}

const positions = new WeakMap();
export const posOf = (x) => (x && typeof x === 'object' ? positions.get(x) : undefined);

export function read(text, file = '') {
  const out = [];
  let i = 0;
  const err = (msg) => { throw new CanonError(file || 'input', 'E001', `${msg} at ${lineCol(text, i)}`); };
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
        if (i >= text.length) { i = start; err('unclosed ('); }
        if (text[i] === ')') { i++; break; }
        items.push(one());
      }
      positions.set(items, start);
      return items;
    }
    if (c === ')') err('unexpected )');
    if (c === '"') {
      let j = i + 1, s = '';
      while (j < text.length && text[j] !== '"') {
        if (text[j] === '\\') { j++; s += { n: '\n', t: '\t' }[text[j]] ?? text[j]; j++; } else s += text[j++];
      }
      if (j >= text.length) err('unclosed string');
      i = j + 1;
      const r = { str: s };
      positions.set(r, start);
      return r;
    }
    let j = i;
    while (j < text.length && !/[\s()";]/.test(text[j])) j++;
    const tok = text.slice(i, j);
    i = j;
    if (/^-?[0-9]+$/.test(tok)) { const r = { num: BigInt(tok) }; positions.set(r, start); return r; }
    return tok;
  };
  // (a `#lang provable-lisp` line before the first form: the file's dialect, skipped)
  skip();
  if (text.startsWith('#lang', i)) { while (i < text.length && text[i] !== '\n') i++; }
  for (;;) {
    skip();
    if (i >= text.length) return out;
    out.push(one());
  }
}

export function lineCol(text, pos) {
  const before = text.slice(0, pos);
  const line = before.split('\n').length;
  return `line ${line}`;
}

/** Print an s-expression in Canon syntax. */
export function show(x) {
  if (Array.isArray(x)) return `(${x.map(show).join(' ')})`;
  if (typeof x === 'bigint') return String(x);
  if (x && typeof x === 'object') {
    if ('num' in x) return String(x.num);
    if ('str' in x) return JSON.stringify(x.str);
  }
  return String(x);
}

/** Pretty-print with line breaks between the keyword arguments of a long form. */
export function pretty(x, indent = 0) {
  const flat = show(x);
  if (flat.length + indent <= 78 || !Array.isArray(x)) return flat;
  const head = show(x[0]);
  const pad = ' '.repeat(indent + 2);
  let s = `(${head}`;
  for (let k = 1; k < x.length; k++) {
    const item = x[k];
    if (typeof item === 'string' && item.startsWith(':') && k + 1 < x.length) {
      s += `\n${pad}${item} ${pretty(x[k + 1], indent + 3 + item.length)}`;
      k++;
    } else s += (k === 1 && !Array.isArray(item) ? ' ' : `\n${pad}`) + pretty(item, indent + 2);
  }
  return s + ')';
}
