// A small s-expression reader for events (Common Lisp syntax).
// Symbols are upcased (|Abc| keeps its case); integers become {num},
// rationals {num, den} (in lowest terms, den > 1), #c(r i) {re, im},
// characters #\c {char}, strings {str}; 'x becomes (QUOTE x).

const gcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; };
/** A rational number as {num} or {num, den}. */
export function rational(n, d = 1) {
  if (d === 0) throw new ParseError('division by zero in a rational', 0);
  if (d < 0) { n = -n; d = -d; }
  const g = gcd(n, d) || 1;
  n /= g; d /= g;
  return d === 1 ? { num: n } : { num: n, den: d };
}
const CHAR_NAMES = { SPACE: 32, NEWLINE: 10, TAB: 9, PAGE: 12, RUBOUT: 127, RETURN: 13, BACKSPACE: 8, LINEFEED: 10 };
/** Parse a numeric token (decimal or #b/#o/#x integers and ratios), or null. */
function numberToken(tok) {
  let radix = 10, body = tok;
  const m = /^#([box])(.*)$/i.exec(tok);
  if (m) { radix = { b: 2, o: 8, x: 16 }[m[1].toLowerCase()]; body = m[2]; }
  const digits = { 2: '[01]', 8: '[0-7]', 10: '[0-9]', 16: '[0-9a-fA-F]' }[radix];
  const re = new RegExp(`^([+-]?)(${digits}+)(?:/(${digits}+))?$`);
  const r = re.exec(body);
  if (!r) return null;
  const n = parseInt(r[2], radix) * (r[1] === '-' ? -1 : 1);
  if (!Number.isSafeInteger(n)) return null;
  return r[3] !== undefined ? rational(n, parseInt(r[3], radix)) : { num: n };
}

export class ParseError extends Error {
  constructor(msg, pos) { super(msg); this.pos = pos; }
}

/** Read all top-level forms, throwing on a syntax error. */
export function readAll(text) {
  const r = readEvents(text);
  if (r.error) throw new ParseError(r.error.message, r.error.pos);
  return r.events.map((e) => e.sexp);
}

/**
 * Read the top-level forms of `text` with their source ranges.
 * Returns {events: [{sexp, start, end}], error: {message, pos, start} | null};
 * on a syntax error, the forms before it are still returned.
 */
export function readEvents(text) {
  let i = 0;
  const out = [];
  const ws = () => {
    for (;;) {
      while (i < text.length && /\s/.test(text[i])) i++;
      if (text[i] === ';') { while (i < text.length && text[i] !== '\n') i++; continue; }
      if (text[i] === '#' && text[i + 1] === '|') { const e = text.indexOf('|#', i); i = e < 0 ? text.length : e + 2; continue; }
      return;
    }
  };
  const read = () => {
    ws();
    if (i >= text.length) throw new ParseError('unexpected end of input', i);
    const c = text[i];
    if (c === '(') {
      i++;
      const l = [];
      l.spans = []; // source range of each element (non-enumerable use only)
      for (;;) {
        ws();
        if (i >= text.length) throw new ParseError('missing )', i);
        if (text[i] === ')') { i++; return l; }
        if (text[i] === '.' && /[\s()]/.test(text[i + 1] ?? ' ')) {
          i++;
          if (l.length === 0) throw new ParseError('bad dotted pair', i);
          l.tail = read();
          ws();
          if (text[i] !== ')') throw new ParseError('expected ) after dotted tail', i);
          i++;
          return l;
        }
        const s0 = i;
        l.push(read());
        l.spans.push([s0, i]);
      }
    }
    if (c === ')') throw new ParseError('unexpected )', i);
    if (c === "'") { i++; return ['QUOTE', read()]; }
    if (c === '`') { i++; return ['QUASIQUOTE', read()]; }
    if (c === ',') {
      i++;
      if (text[i] === '@') { i++; return ['UNQUOTE-SPLICING', read()]; }
      return ['UNQUOTE', read()];
    }
    if (c === '#' && text[i + 1] === '\\') {
      // a character: #\a, #\Space, #\(
      let j = i + 3;
      while (j < text.length && !/[\s()'`,";]/.test(text[j])) j++;
      const name = text.slice(i + 2, Math.max(j, i + 3));
      i = Math.max(j, i + 3);
      if ([...name].length === 1) return { char: name.codePointAt(0) };
      const code = CHAR_NAMES[name.toUpperCase()];
      if (code === undefined) throw new ParseError(`unknown character name #\\${name}`, i);
      return { char: code };
    }
    if ((c === '#') && /[cC]/.test(text[i + 1] ?? '') && text[i + 2] === '(') {
      i += 2;
      const parts = read();
      const ok = (x) => x && typeof x === 'object' && !Array.isArray(x) && x.num !== undefined;
      if (!Array.isArray(parts) || parts.length !== 2 || !ok(parts[0]) || !ok(parts[1])) throw new ParseError('#c needs two rationals', i);
      const [re, im] = parts;
      return im.num === 0 ? re : { re, im };
    }
    if (c === '|') {
      // |sym| keeps its case
      let s = '', j = i + 1;
      for (;;) {
        if (j >= text.length) throw new ParseError('unterminated |symbol|', j);
        if (text[j] === '|') break;
        if (text[j] === '\\') j++;
        s += text[j++];
      }
      i = j + 1;
      return s;
    }
    if (c === '"') {
      // a string (used for docstrings and goal names)
      let s = '', j = i + 1;
      for (;;) {
        if (j >= text.length) throw new ParseError('unterminated string', j);
        if (text[j] === '"') break;
        if (text[j] === '\\') j++;
        s += text[j++];
      }
      i = j + 1;
      return { str: s };
    }
    let j = i;
    while (j < text.length && !/[\s()'`,";]/.test(text[j])) j++;
    const tok = text.slice(i, j);
    i = j;
    const n = numberToken(tok);
    if (n) return n;
    // package prefixes (acl2::foo, fty::bar) are dropped: there is one package
    // for user symbols; KEYWORD::foo is :foo
    const m = /^([^:]+)::?(.+)$/.exec(tok);
    if (m && !tok.startsWith(':')) return (m[1].toUpperCase() === 'KEYWORD' ? ':' : '') + m[2].toUpperCase();
    return tok.toUpperCase();
  };
  for (;;) {
    ws();
    if (i >= text.length) return { events: out, error: null };
    const start = i;
    try {
      const sexp = read();
      out.push({ sexp, start, end: i });
    } catch (e) {
      if (!(e instanceof ParseError)) throw e;
      return { events: out, error: { message: e.message, pos: Math.min(e.pos ?? i, text.length), start } };
    }
  }
}

export function show(s) {
  if (Array.isArray(s)) return '(' + s.map(show).join(' ') + (s.tail !== undefined ? ' . ' + show(s.tail) : '') + ')';
  if (typeof s === 'object') return showAtom(s);
  return typeof s === 'string' ? s.toLowerCase() : s;
}

/** Print a non-symbol atom in Lisp syntax. */
export function showAtom(s) {
  if (s.str !== undefined) return JSON.stringify(s.str);
  if (s.char !== undefined) return '#\\' + ({ 32: 'Space', 10: 'Newline', 9: 'Tab' }[s.char] ?? String.fromCodePoint(s.char));
  if (s.re !== undefined) return `#c(${showAtom(s.re)} ${showAtom(s.im)})`;
  return s.den ? `${s.num}/${s.den}` : String(s.num);
}
