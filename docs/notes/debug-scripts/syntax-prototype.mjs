// Prototype of ADR 0010 (syntaxes): the document model, and a reader and a
// printer for each of the two syntaxes, `sexpr` and `pythonic`.
//
//   node syntax-prototype.mjs to-pythonic FILE     print FILE (sexpr) as pythonic
//   node syntax-prototype.mjs to-sexpr FILE        print FILE (pythonic) as sexpr
//   node syntax-prototype.mjs fmt FILE             FILE in its own syntax, canonical layout
//   node syntax-prototype.mjs corpus FILE..        round-trip every chunk of the files
//
// It is a design check, not the implementation (that is canon's, in Rust).
// Known limits, each reported as `unhosted` rather than converted wrongly:
// in pythonic, a comment on a node that has no line of its own in a sugared
// form and a comment before a closing bracket of a sugared form.

import { readFileSync } from 'node:fs';

const W = 78;
const INFIX = { '->': 0, '??': 1, or: 2, and: 3, '=': 4, '<': 4, '<=': 4, '>': 4, '>=': 4, '+': 5, '-': 5, '*': 6, '/': 6, '%': 6 };
const MAXL = 6;
// a form's keyword in pythonic: the sexpr name, a def without its prefix
const PY = { defun: 'fun', defthm: 'thm', deftest: 'test', defprop: 'prop', deftype: 'type', defalias: 'alias', defconstant: 'const', definterface: 'interface', defimpl: 'impl', mutual: 'mutual', match: 'match', if: 'if', let: 'let' };
const SX = Object.fromEntries(Object.entries(PY).map(([a, b]) => [b, a]));
const ROWKW = new Set(Object.values(PY));
// the characters no symbol may contain (in either syntax), so that both read it back
// forms never written on one line; keywords whose value is a list of names
const TALL = new Set(['defun', 'definterface', 'defimpl', 'mutual']);
const NAMES = new Set([':use', ':do-not', ':rule-classes', ':do_not', ':rule_classes']);
const RESERVED = /[,\[\]{}|#]/;

// ---------------------------------------------------------------- the model
// node: {t:'sym'|'num'|'str', v} or {t:'list', items, dangle}; every node has
// lead (own-line comments and blank lines before it) and trail (a comment
// after it on its line). A comment is {n, text}: n leader characters.
const mk = (t, v) => ({ t, v, lead: [], trail: null });
const mkList = (items) => ({ t: 'list', items, dangle: [], lead: [], trail: null });
const isList = (n) => n.t === 'list';
const isSym = (n) => n.t === 'sym';
const isKw = (n) => isSym(n) && n.v.startsWith(':');
const isOp = (n) => isSym(n) && Object.hasOwn(INFIX, n.v);
const isRowKw = (n) => isSym(n) && ROWKW.has(n.v);
// (a binder's name may be a form's keyword: a `:` follows it, no expression)
const binderName = (n) => isSym(n) && !isKw(n) && !isOp(n) && n.v !== 'mutual';
const plain = (n) => isSym(n) && !isKw(n) && !isOp(n) && !isRowKw(n) && n.v !== 'fn';
const own = (n) => n.lead.length > 0 || n.trail !== null;
const clean = (n) => !own(n) && !(isList(n) && n.dangle.length);
const isInt = (s) => /^-?[0-9]+$/.test(s);
const atomOf = (tok) => (isInt(tok) ? mk('num', tok) : mk('sym', tok));
const strText = (s) => '"' + s.replace(/[\\"]/g, (c) => '\\' + c).replace(/\n/g, '\\n').replace(/\t/g, '\\t') + '"';
const text = (n) => (n.t === 'str' ? strText(n.v) : n.v);
const sp = (k) => ' '.repeat(k);

// a name between the syntaxes: sexpr's rev-append is pythonic's rev_append,
// and the other way round; a symbol without a letter (-, ->, _) is the same
const swapName = (v) => (/\p{L}/u.test(v) ? v.replace(/[-_]/g, (c) => (c === '-' ? '_' : '-')) : v);
function swapNames(n) {
  const m = isList(n) ? { ...n, items: n.items.map(swapNames) } : { ...n, v: isSym(n) ? swapName(n.v) : n.v };
  return m;
}
const swapDoc = (doc) => ({ ...doc, items: doc.items.map(swapNames) });
export function strip(n) {
  const m = isList(n) ? mkList(n.items.map(strip)) : mk(n.t, n.v);
  return m;
}
export function same(a, b, trivia = true) {
  if (a.t !== b.t) return false;
  if (trivia && JSON.stringify([a.lead, a.trail, a.dangle ?? []]) !== JSON.stringify([b.lead, b.trail, b.dangle ?? []])) return false;
  if (!isList(a)) return a.v === b.v;
  return a.items.length === b.items.length && a.items.every((x, i) => same(x, b.items[i], trivia));
}
const trimBlanks = (xs) => { while (xs.length && xs[xs.length - 1].blank) xs.pop(); return xs; };
const pushBlank = (xs) => { if (!(xs.length && xs[xs.length - 1].blank)) xs.push({ blank: true }); };

function readString(s, i) {
  let j = i + 1, out = '';
  while (j < s.length && s[j] !== '"') {
    if (s[j] === '\\' && j + 1 < s.length) { j++; out += s[j] === 'n' ? '\n' : s[j] === 't' ? '\t' : s[j]; } else out += s[j];
    j++;
  }
  if (j >= s.length) throw new Error('unclosed string');
  return [out, j + 1];
}
function langLine(line) {
  const parts = line.trim().split(/\s+/).slice(1);
  if (parts[0] !== 'provable-lisp') throw new Error('unknown dialect ' + parts[0]);
  const args = parts.slice(1);
  let syntax = 'sexpr'; const rest = [];
  for (let k = 0; k < args.length; k += 2) {
    if (args[k] === ':syntax') syntax = args[k + 1]; else rest.push(args[k], args[k + 1]);
  }
  if (syntax !== 'sexpr' && syntax !== 'pythonic') throw new Error('unknown syntax ' + syntax);
  return { syntax, rest };
}
export function syntaxOf(src) {
  for (const line of src.split('\n')) {
    const l = line.trim();
    if (l === '' || l.startsWith(';')) continue;
    return /^#lang(\s|$)/.test(l) ? langLine(l).syntax : 'sexpr';
  }
  return 'sexpr';
}

// --------------------------------------------------------------- sexpr reader
export function readS(s) {
  let i = 0, line = 1, pending = [], lastDone = null, lastDoneLine = 0, tokLine = 0, any = false;
  const doc = { rest: [], items: [], dangle: [] };
  const ws = () => {
    for (;;) {
      let nl = 0;
      while (i < s.length && /\s/.test(s[i])) { if (s[i] === '\n') { nl++; line++; } i++; }
      if (nl >= 2 && any) pushBlank(pending);
      if (s[i] !== ';') return;
      let n = 0; while (s[i + n] === ';') n++;
      let j = i; while (j < s.length && s[j] !== '\n') j++;
      const c = { n, text: s.slice(i + n, j).trimEnd() };
      i = j;
      if (tokLine === line && lastDone && lastDoneLine === line) lastDone.trail = c; else pending.push(c);
    }
  };
  const done = (n) => { lastDone = n; lastDoneLine = line; tokLine = line; any = true; return n; };
  const one = () => {
    const lead = pending; pending = [];
    let n;
    if (s[i] === '(') {
      i++; tokLine = line; lastDone = null; any = true;
      const items = [];
      for (;;) {
        ws();
        if (i >= s.length) throw new Error('unclosed (');
        if (s[i] === ')') break;
        items.push(one());
      }
      n = mkList(items);
      // a comment after the last element, the closer on a later line: it is the list's
      const last = items[items.length - 1];
      if (last && last.trail && lastDoneLine !== line) { n.dangle.push(last.trail); last.trail = null; }
      n.dangle.push(...trimBlanks(pending)); pending = [];
      i++;
    } else if (s[i] === ')') throw new Error('unexpected )');
    else if (s[i] === '"') { const [v, j] = readString(s, i); i = j; n = mk('str', v); } else {
      let j = i; while (j < s.length && !/[\s()";]/.test(s[j])) j++;
      const tok = s.slice(i, j); i = j;
      if (RESERVED.test(tok) || (tok.endsWith(':'))) throw new Error('reserved character in symbol ' + tok);
      n = atomOf(tok);
    }
    n.lead = lead;
    return done(n);
  };
  ws();
  if (s.startsWith('#lang', i)) {
    let j = i; while (j < s.length && s[j] !== '\n') j++;
    const l = langLine(s.slice(i, j));
    if (l.syntax !== 'sexpr') throw new Error('not a sexpr file');
    doc.rest = l.rest; i = j; any = true;
  }
  for (;;) { ws(); if (i >= s.length) break; doc.items.push(one()); }
  doc.dangle = trimBlanks(pending);
  return doc;
}

// -------------------------------------------------------------- sexpr printer
const cmtS = (c) => ';'.repeat(c.n) + c.text;
const cmtP = (c) => '#'.repeat(c.n) + c.text;
function header(n, ctx) {
  const h = n.items[0];
  if (!h || !isSym(h)) return -1; // a data list
  if (ctx === 'member' && plain(h) && n.items.length >= 3 && isList(n.items[1])) return 2;
  const k = { defun: 3, defthm: 2, deftest: 2, defprop: 2, deftype: 1, definterface: 1, defimpl: 2, match: 1, let: 1, if: 1, fn: 1, mutual: 0 }[h.v];
  if (k !== undefined) return k;
  return n.items[1] && !isList(n.items[1]) && !isKw(n.items[1]) ? 1 : 0;
}
const childCtx = (n) => (isList(n) && n.items[0] && isSym(n.items[0]) && (n.items[0].v === 'definterface' || n.items[0].v === 'defimpl') ? 'member' : null);
function flatS(n) {
  if (!isList(n)) return text(n);
  if (n.dangle.length || (n.items[0] && isSym(n.items[0]) && TALL.has(n.items[0].v) && n.items.length > 1)) return null;
  const parts = [];
  for (const x of n.items) { if (own(x)) return null; const f = flatS(x); if (f === null) return null; parts.push(f); }
  return '(' + parts.join(' ') + ')';
}
// the node at column `col` (its first line starts there)
function printS(n, col, ctx) {
  const f = flatS(n);
  if (f !== null && col + f.length <= W && !f.includes('\n')) return f;
  if (!isList(n)) return f;
  const its = n.items, cc = childCtx(n);
  let out = '(', k = 0;
  let hd = header(n, ctx);
  const ind = col + (hd < 0 ? 1 : 2);
  if (its.length && !its[0].lead.length) {
    // the head, and the header arguments that fit on its line
    const f0 = hd < 0 ? null : flatS(its[0]);
    if (f0 !== null) {
      out += f0; k = 1; let c = col + 1 + f0.length;
      if (its[0].trail) { out += ' ' + cmtS(its[0].trail); hd = 0; }
      while (k <= hd && k < its.length && !own(its[k])) {
        const fk = flatS(its[k]);
        if ((fk === null || c + 1 + fk.length > W) && isList(its[k]) && !own(its[k])) { out += ' ' + printS(its[k], c + 1, cc); k++; break; }
        if (fk === null || c + 1 + fk.length > W) break;
        out += ' ' + fk; c += 1 + fk.length; k++;
      }
    } else if (hd < 0) { out += printS(its[0], col + 1, cc) + (its[0].trail ? ' ' + cmtS(its[0].trail) : ''); k = 1; }
  }
  const line = (str) => { out += '\n' + sp(ind) + str; };
  while (k < its.length) {
    const x = its[k];
    for (const c of x.lead) out += '\n' + (c.blank ? '' : sp(ind) + cmtS(c));
    const y = its[k + 1];
    if (isKw(x) && !x.trail && y && !y.lead.length) {
      line(x.v + ' ' + printS(y, ind + x.v.length + 1, cc) + (y.trail ? ' ' + cmtS(y.trail) : '')); k += 2;
    } else { line(printS(x, ind, cc) + (x.trail ? ' ' + cmtS(x.trail) : '')); k++; }
  }
  for (const c of n.dangle) out += '\n' + (c.blank ? '' : sp(ind) + cmtS(c));
  const last = its[its.length - 1];
  if (n.dangle.length || (last && last.trail)) out += '\n' + sp(ind);
  return out + ')';
}
const langText = (doc, syntax) => '#lang provable-lisp' + (syntax === 'pythonic' ? ' :syntax pythonic' : '') + doc.rest.map((a) => ' ' + a).join('');
export function showS(doc) {
  let out = langText(doc, 'sexpr') + '\n';
  for (const n of doc.items) {
    for (const c of n.lead) out += (c.blank ? '' : cmtS(c)) + '\n';
    out += printS(n, 0, null) + (n.trail ? ' ' + cmtS(n.trail) : '') + '\n';
  }
  for (const c of doc.dangle) out += (c.blank ? '' : cmtS(c)) + '\n';
  return out;
}

// ----------------------------------------------------------- pythonic printer
class Unhosted extends Error {}
const ITEM = 0, ELEM = 1, TIGHT = 2;
const okName = (n) => isSym(n) && !own(n);
const okParams = (n) => isList(n) && clean(n);
function row(n, ctx) {
  if (!isList(n) || n.dangle.length) return null;
  const it = n.items, h = it[0];
  if (!h || !isSym(h) || own(h)) return null;
  switch (h.v) {
    case 'defun': return it.length >= 5 && okName(it[1]) && okParams(it[2]) ? { k: 'def', kw: 'fun ', name: 1, type: 3, body: 4 } : null;
    case 'defthm': case 'deftest': case 'defprop':
      return it.length >= 4 && okName(it[1]) && okParams(it[2]) ? { k: 'def', kw: PY[h.v] + ' ', name: 1, type: 0, body: 3 } : null;
    case 'deftype': return it.length >= 3 ? { k: 'type' } : null;
    case 'defalias': return it.length >= 3 ? { k: 'blk', heads: [1], body: 2, ctx: null } : null;
    // (a constant with a type is written with the arrow, as a def's result is)
    case 'defconstant': return it.length >= 3 && okName(it[1]) ? { k: 'const', type: it.length > 3 ? 2 : 0, body: it.length > 3 ? 3 : 2 } : null;
    case 'definterface': return it.length >= 3 ? { k: 'blk', heads: [1], body: 2, ctx: 'member' } : null;
    case 'defimpl': return it.length >= 4 ? { k: 'blk', heads: [1, 2], body: 3, ctx: 'member' } : null;
    case 'mutual': return it.length >= 2 ? { k: 'blk', heads: [], body: 1, ctx: null } : null;
    case 'match': return it.length >= 3 && it.slice(2).every((c) => isList(c) && c.items.length >= 2 && !c.dangle.length) ? { k: 'match' } : null;
    case 'if': return it.length === 4 ? { k: 'if' } : null;
    case 'let':
      return it.length >= 3 && isList(it[1]) && clean(it[1]) && it[1].items.length >= 1 && it[1].items.every((b) => isList(b) && clean(b) && b.items.length === 2 && okName(b.items[0])) ? { k: 'let' } : null;
    case 'fn': return it.length === 3 && isList(it[1]) && clean(it[1]) && it[1].items.every((p) => plain(p) && !own(p)) ? { k: 'fn' } : null;
  }
  if (ctx === 'member' && plain(h) && it.length >= 3 && okParams(it[1])) return { k: 'def', kw: '', name: 0, type: 2, body: 3 };
  return null;
}
const isInfix = (n) => isList(n) && n.items.length >= 3 && isOp(n.items[0]) && !own(n.items[0]) && !n.dangle.length;
const isCall = (n) => isList(n) && n.items.length >= 1 && isSym(n.items[0]) && !isRowKw(n.items[0]) && n.items[0].v !== 'fn' && !own(n.items[0]);
const isBinder = (n) => isList(n) && n.items.length === 2 && binderName(n.items[0]) && !own(n.items[0]) && !n.dangle.length;
// the elements of a bracketed list as parts: a keyword with its value, a binder, or one element
function parts(items, binders) {
  const out = [];
  for (let k = 0; k < items.length; k++) {
    const x = items[k], y = items[k + 1];
    if (isKw(x) && !x.trail && y && !y.lead.length) { out.push({ kw: x, v: y, names: NAMES.has(x.v) && isList(y) }); k++; } else if (binders && isBinder(x)) out.push({ b: x }); else out.push({ e: x });
  }
  return out;
}
// a form's keyword as a symbol, where an expression follows it: in parentheses
const guard = (n, s) => (s !== null && isRowKw(n) && !own(n) ? '(' + s + ')' : s);
const fc = (n, pos, ctx) => (own(n) ? null : flatP(n, pos, ctx));
// (a block on its header's line holds no form with a block of its own)
const inl = (n, pos, ctx) => (pos === ITEM && row(n, ctx) ? null : fc(n, pos, ctx));
function flatParts(items, binders) {
  const out = [];
  for (const p of parts(items, binders)) {
    let s;
    if (p.kw) { if (own(p.kw)) return null; const v = fc(p.v, ELEM, p.names ? 'names' : null); if (v === null) return null; s = p.kw.v + ' ' + v; } else if (p.b) { const v = own(p.b) ? null : fc(p.b.items[1], ELEM); if (v === null) return null; s = p.b.items[0].v + ': ' + v; } else s = fc(p.e, ELEM);
    if (s === null) return null;
    out.push(s);
  }
  return out.join(', ');
}
// the node on one line (its own lead and trail are its host's), or null
function flatP(n, pos, ctx) {
  const par = (s) => (s === null ? null : pos === TIGHT ? '(' + s + ')' : s);
  if (!isList(n)) return pos === TIGHT && (isKw(n) || isOp(n) || n.v === 'mutual') ? '(' + text(n) + ')' : text(n);
  if (n.dangle.length) return null;
  const it = n.items;
  if (ctx === 'names') { const ps = flatParts(it, false); return ps === null ? null : `[${ps}]`; }
  const r = row(n, ctx), inner = pos === ITEM ? ITEM : TIGHT;
  if (r) {
    if (r.k === 'if') {
      // (an `if` with a line of its own is written over lines, as a statement)
      if (pos === ITEM) return null;
      const [c, a, b] = [fc(it[1], TIGHT), guard(it[2], fc(it[2], TIGHT)), fc(it[3], TIGHT)];
      return c === null || a === null || b === null ? null : par(`if ${c}: ${a} else: ${b}`);
    }
    if (r.k === 'type') {
      if (it.length !== 3) return null;
      const h = fc(it[1], TIGHT), c = fc(it[2], TIGHT, 'ctor');
      return h === null || c === null ? null : par(`type ${h} | ${c}`);
    }
    if (r.k === 'match') {
      if (pos === ITEM) return null;
      let s = fc(it[1], TIGHT); if (s === null) return null; s = 'match ' + s;
      for (const c of it.slice(2)) {
        if (own(c) || c.items.length !== 2) return null;
        const p = fc(c.items[0], TIGHT), b = fc(c.items[1], TIGHT);
        if (p === null || b === null) return null;
        s += ` | ${p}: ${b}`;
      }
      return par(s);
    }
    if (r.k === 'let') {
      if (it.length !== 3) return null;
      const bs = [];
      for (const b of it[1].items) { const v = fc(b.items[1], TIGHT); if (v === null) return null; bs.push(`${b.items[0].v} := ${v}`); }
      const body = inl(it[2], inner);
      return body === null ? null : par(`let ${bs.join(', ')}: ${body}`);
    }
    if (r.k === 'fn') {
      const body = inl(it[2], inner);
      return body === null ? null : par(`fn(${it[1].items.map(text).join(', ')}): ${body}`);
    }
    if (r.k === 'def') {
      const ps = flatParts(it[r.name + 1].items, true); if (ps === null) return null;
      let s = `${r.kw}${it[r.name].v}(${ps})`;
      if (r.type) { const t = fc(it[r.type], TIGHT); if (t === null) return null; s += ' -> ' + t; }
      if (it.length === r.body) return par(s);
      if (it.length !== r.body + 1 || r.kw === 'fun ') return null;
      const body = inl(it[r.body], inner);
      return body === null ? null : par(`${s}: ${body}`);
    }
    if (r.k === 'const') {
      if (it.length !== r.body + 1) return null;
      let s = 'const ' + it[1].v;
      if (r.type) { const t = fc(it[r.type], TIGHT); if (t === null) return null; s += ' -> ' + t; }
      const body = inl(it[r.body], inner);
      return body === null ? null : par(`${s}: ${body}`);
    }
    if (r.k === 'blk') {
      if (it.length !== r.body + 1 || TALL.has(it[0].v)) return null;
      let s = PY[it[0].v];
      for (const h of r.heads) { const t = fc(it[h], TIGHT); if (t === null) return null; s += ' ' + t; }
      const body = inl(it[r.body], inner, r.ctx);
      return body === null ? null : par(`${s}: ${body}`);
    }
  }
  if (isInfix(n)) {
    const op = it[0].v, as = [];
    for (const a of it.slice(1)) {
      let s = fc(a, TIGHT); if (s === null) return null;
      if (isInfix(a) && INFIX[a.items[0].v] <= INFIX[op]) s = '(' + s + ')';
      as.push(s);
    }
    const s = as.join(` ${op} `);
    return ctx === 'member' && op === '->' ? '(' + s + ')' : s;
  }
  if (isCall(n)) { const ps = flatParts(it.slice(1), ctx === 'ctor' || it[0].v === ':instance'); return ps === null ? null : `${it[0].v}(${ps})`; }
  const ps = flatParts(it, false);
  return ps === null ? null : `[${ps}]`;
}
// the node starting at column `col` of a line indented `ind`
function printP(n, pos, ind, col, ctx) {
  const f = flatP(n, pos, ctx);
  if (f !== null && col + f.length <= W) return f;
  if (!isList(n)) return f;
  return brokenP(n, pos, ind, ctx);
}
const leadP = (n, ind) => n.lead.map((c) => (c.blank ? '' : sp(ind) + cmtP(c)) + '\n').join('');
const trailP = (n) => (n.trail ? '  ' + cmtP(n.trail) : '');
// a node in a slot that has no line of its own: in parentheses when it carries a comment
function tight(n, ind, col) {
  if (!own(n)) return printP(n, TIGHT, ind, col);
  return '(\n' + leadP(n, ind + 2) + sp(ind + 2) + printP(n, ITEM, ind + 2, ind + 2) + trailP(n) + '\n' + sp(ind) + ')';
}
function brokenParts(items, binders, ind, dangle) {
  let out = '';
  const ps = parts(items, binders), c = ind + 2;
  ps.forEach((p, k) => {
    const first = p.kw ?? p.b ?? p.e, last = p.kw ? p.v : first;
    let s;
    if (p.kw) s = p.kw.v + ' ' + (own(p.v) && p.v.lead.length ? tight(p.v, c, c) : printP(p.v, ELEM, c, c + p.kw.v.length + 1, p.names ? 'names' : null));
    else if (p.b) { const nm = p.b.items[0].v, t = p.b.items[1]; s = nm + ': ' + (own(t) ? tight(t, c, c) : printP(t, ELEM, c, c + nm.length + 2)); } else s = printP(p.e, ELEM, c, c);
    out += leadP(first, c) + sp(c) + s + (k < ps.length - 1 ? ',' : '') + trailP(last) + '\n';
    if (p.kw && p.kw.lead.length && p.v.lead.length) throw new Unhosted('comment between a keyword and its value');
  });
  for (const d of dangle) out += (d.blank ? '' : sp(c) + cmtP(d)) + '\n';
  return out;
}
// the items of a block, each on its line at column `c`
function block(items, c, ctx) {
  let out = '';
  for (let k = 0; k < items.length; k++) {
    const x = items[k], y = items[k + 1];
    out += '\n' + leadP(x, c) + sp(c);
    if (isKw(x) && !x.trail && y && !y.lead.length) { out += x.v + ' ' + printP(y, ELEM, c, c + x.v.length + 1, NAMES.has(x.v) ? 'names' : null) + trailP(y); k++; } else out += printP(x, ITEM, c, c, ctx) + trailP(x);
  }
  return out;
}
function brokenP(n, pos, ind, ctx) {
  const it = n.items, r = ctx === 'names' ? null : row(n, ctx);
  if (r && pos !== ITEM) return '(\n' + sp(ind + 2) + printP(n, ITEM, ind + 2, ind + 2, ctx) + '\n' + sp(ind) + ')';
  if (r) {
    if (r.k === 'if') {
      let s = 'if ' + tight(it[1], ind, ind + 3) + ':' + block([it[2]], ind + 2, null), e = it[3];
      // (an `if` in the else place is an elif; a comment before it is before the elif)
      while (!e.trail && row(e, null)?.k === 'if') {
        s += '\n' + leadP(e, ind) + sp(ind) + 'elif ' + tight(e.items[1], ind, ind + 5) + ':' + block([e.items[2]], ind + 2, null);
        e = e.items[3];
      }
      return s + '\n' + sp(ind) + 'else:' + block([e], ind + 2, null);
    }
    if (r.k === 'type') {
      let s = 'type ' + tight(it[1], ind, ind + 5);
      for (const c of it.slice(2)) s += '\n' + leadP(c, ind) + sp(ind) + '| ' + printP(c, ITEM, ind + 2, ind + 2, 'ctor') + trailP(c);
      return s;
    }
    if (r.k === 'match') {
      let s = 'match ' + tight(it[1], ind, ind + 6);
      for (const c of it.slice(2)) {
        s += '\n' + leadP(c, ind) + sp(ind) + '| ' + tight(c.items[0], ind + 2, ind + 2) + ':';
        const body = c.items.slice(1), f = body.length === 1 ? inl(body[0], ITEM) : null;
        const lastLine = s.slice(s.lastIndexOf('\n') + 1);
        if (f !== null && lastLine.length + 1 + f.length <= W) s += ' ' + f; else s += block(body, ind + 2, null);
        s += trailP(c);
      }
      return s;
    }
    if (r.k === 'let') {
      const bs = it[1].items.map((b) => `${b.items[0].v} := ${tight(b.items[1], ind + 4, ind + 4)}`);
      const one = bs.join(', ');
      const head = !one.includes('\n') && ind + one.length + 5 <= W ? one : bs.join(',\n' + sp(ind + 4));
      return `let ${head}:` + block(it.slice(2), ind + 2, null);
    }
    if (r.k === 'fn') return `fn(${it[1].items.map(text).join(', ')}):` + block([it[2]], ind + 2, null);
    if (r.k === 'def') {
      const ps = it[r.name + 1].items, fp = flatParts(ps, true);
      let s = r.kw + it[r.name].v + '(';
      s += fp !== null && ind + s.length + fp.length + 1 <= W ? fp + ')' : '\n' + brokenParts(ps, true, ind, []) + sp(ind) + ')';
      if (r.type) s += ' -> ' + tight(it[r.type], ind, ind + s.length - s.lastIndexOf('\n') + 3);
      return it.length === r.body ? s : s + ':' + block(it.slice(r.body), ind + 2, null);
    }
    if (r.k === 'const') {
      let s = 'const ' + it[1].v;
      if (r.type) s += ' -> ' + tight(it[r.type], ind, ind + s.length + 4);
      return s + ':' + block(it.slice(r.body), ind + 2, null);
    }
    if (r.k === 'blk') {
      let s = PY[it[0].v];
      for (const h of r.heads) s += ' ' + guard(it[h], tight(it[h], ind, ind + s.length + 1));
      return s + ':' + block(it.slice(r.body), ind + 2, r.ctx);
    }
  }
  // (an operator's call too long for its line is written as a call)
  if (isCall(n) && ctx !== 'names') return `${it[0].v}(\n` + brokenParts(it.slice(1), ctx === 'ctor' || it[0].v === ':instance', ind, n.dangle) + sp(ind) + ')';
  return '[\n' + brokenParts(it, false, ind, n.dangle) + sp(ind) + ']';
}
export function showP(doc0) {
  const doc = swapDoc(doc0);
  let out = langText(doc, 'pythonic') + '\n';
  for (const n of doc.items) { out += leadP(n, 0) + printP(n, ITEM, 0, 0, null) + trailP(n) + '\n'; }
  for (const c of doc.dangle) out += (c.blank ? '' : cmtP(c)) + '\n';
  return out;
}

// ------------------------------------------------------------ pythonic reader
function lexP(s) {
  const toks = []; let i = 0, line = 1, lineStart = 0, pending = [], any = false, lineHasTok = false;
  const doc = { rest: [] };
  const push = (k, v, len, extra = {}) => {
    const col = i - lineStart;
    toks.push({ k, v, line, col, first: !lineHasTok, lead: pending, trail: null, adj: false, ...extra });
    pending = []; lineHasTok = true; any = true; i += len;
  };
  // (the #lang line is the first line)
  if (!s.startsWith('#lang')) throw new Error('a pythonic file starts with its #lang line');
  { let j = 0; while (j < s.length && s[j] !== '\n') j++; const l = langLine(s.slice(0, j)); if (l.syntax !== 'pythonic') throw new Error('not a pythonic file'); doc.rest = l.rest; i = j; any = true; }
  for (;;) {
    let nl = 0;
    while (i < s.length && /\s/.test(s[i])) { if (s[i] === '\n') { nl++; line++; lineStart = i + 1; lineHasTok = false; } i++; }
    if (nl >= 2 && any) pushBlank(pending);
    if (i >= s.length) break;
    const c = s[i];
    if (c === '#') {
      let n = 0; while (s[i + n] === '#') n++;
      let j = i; while (j < s.length && s[j] !== '\n') j++;
      const cm = { n, text: s.slice(i + n, j).trimEnd() }; i = j;
      if (lineHasTok) toks[toks.length - 1].trail = cm; else pending.push(cm);
    } else if (c === '(') push('(', c, 1, { adj: i > 0 && !/[\s(\[,|]/.test(s[i - 1]) && toks.length > 0 && toks[toks.length - 1].k === 'atom' && toks[toks.length - 1].node.t === 'sym' });
    else if (')[],|'.includes(c)) push(c, c, 1);
    else if (c === '"') { const [v, j] = readString(s, i); push('atom', null, j - i, { node: mk('str', v) }); } else {
      let j = i; while (j < s.length && !/[\s()\[\],"#|]/.test(s[j])) j++;
      let tok = s.slice(i, j);
      if (tok === ':') { push(':', ':', 1); continue; }
      const colon = tok.endsWith(':');
      if (colon) tok = tok.slice(0, -1);
      push('atom', null, tok.length, { node: atomOf(tok) });
      if (colon) push(':', ':', 1);
    }
  }
  return { toks, doc, dangle: trimBlanks(pending) };
}
export function readP(s) {
  const { toks, doc, dangle } = lexP(s);
  let i = 0, free = 0, itemStart = -1;
  const lineIndent = new Map();
  for (const t of toks) if (t.first) lineIndent.set(t.line, t.col);
  const raw = () => toks[i];
  const END = { k: 'end' };
  const peek = () => { const t = toks[i]; return !t || (free === 0 && t.first && i !== itemStart) ? END : t; };
  const err = (m) => { const t = toks[i] ?? toks[toks.length - 1]; throw new Error(`${m} at ${t.line}:${t.col + 1}`); };
  const expect = (k) => { const t = peek(); if (t.k !== k) err(`expected ${k}`); i++; return t; };
  const isAtom = (t, v) => t.k === 'atom' && t.node.t === 'sym' && (v === undefined || t.node.v === v);
  const noLead = (t) => { if (t.lead.length) throw new Unhosted(`comment before a token that starts no item, at ${t.line}`); };
  // the comment after the last token read is the outermost node's that ends there
  const claim = (n, last = toks[i - 1]) => {
    if (!last.trail) return n;
    if (last.owner) last.owner.trail = null;
    last.owner = n; n.trail = last.trail; return n;
  };
  const startsExpr = (t) => t.k === '(' || t.k === '[' || (t.k === 'atom' && !(t.node.t === 'sym' && isOp(t.node) && !(toks[toks.indexOf(t) + 1]?.adj)));
  const elems = (close) => {
    free++;
    const out = [];
    for (;;) {
      let t = peek();
      if (t.k === close) break;
      const lead = t.lead; t.lead = [];
      let n;
      if (isAtom(t) && isKw(t.node) && !toks[i + 1].adj) {
        i++; n = t.node; n.lead = lead; claim(n); out.push(n);
        t = peek();
        if (t.k === ',' || t.k === close) { if (t.k === ',') i++; continue; }
        const vl = t.lead; t.lead = [];
        n = expr(); n.lead = vl;
      } else if (isAtom(t) && binderName(t.node) && toks[i + 1]?.k === ':') {
        i += 2; const ty = expr(); n = mkList([t.node, ty]); n.lead = lead;
      } else { n = expr(); n.lead = lead; }
      claim(n); out.push(n);
      t = peek();
      if (t.k === ',') { i++; if (t.trail) { n.trail = t.trail; } } else if (t.k !== close) err(`expected , or ${close}`);
    }
    const closer = toks[i]; i++; free--;
    const dangle = trimBlanks(closer.lead); closer.lead = [];
    const last = out[out.length - 1];
    if (last && last.trail) { dangle.unshift(last.trail); last.trail = null; if (toks[i - 2].owner === last) toks[i - 2].owner = null; }
    return [out, dangle];
  };
  // the items after a `:`, on its line (one) or as an indented block
  const blockOf = (formTok, ctx) => {
    const colon = toks[i - 1], t = raw();
    if (t && t.line === colon.line) return [item(ctx, false)];
    const base = lineIndent.get(formTok.line);
    if (!t || !t.first || t.col <= base) err('expected a block');
    const col = t.col, saved = free; free = 0;
    const out = [];
    while (raw() && raw().first && raw().col === col && raw().k !== ')' && raw().k !== ']') out.push(...itemLine(ctx));
    free = saved;
    return out;
  };
  const itemLine = (ctx) => {
    const t = raw(), lead = t.lead; t.lead = [];
    itemStart = i;
    if (isAtom(t) && isKw(t.node) && !toks[i + 1]?.adj && toks[i + 1] && toks[i + 1].line === t.line && startsExpr(toks[i + 1])) {
      i++; const kw = t.node; kw.lead = lead;
      const v = expr(); claim(v);
      return [kw, v];
    }
    const n = item(ctx, true); n.lead = lead; return [claim(n)];
  };
  const item = (ctx, lineStart) => {
    if (lineStart) itemStart = i;
    const t = peek();
    if (ctx === 'member' && isAtom(t) && plain(t.node) && toks[i + 1]?.adj) {
      const save = i; i += 2;
      const [ps, dg] = elems(')');
      if (isAtom(peek(), '->') && !dg.length) {
        i++; const ty = expr();
        const body = peek().k === ':' ? (i++, blockOf(t, null)) : [];
        return mkList([t.node, mkList(ps), ty, ...body]);
      }
      i = save;
    }
    return expr();
  };
  const expr = () => level(0);
  const level = (L) => {
    if (L > MAXL) return operand();
    const first = level(L + 1);
    let t = peek();
    if (!(isAtom(t) && INFIX[t.node.v] === L && !toks[i + 1]?.adj)) return first;
    const op = t.node, args = [first];
    while (isAtom(t = peek()) && INFIX[t.node.v] === L && !toks[i + 1]?.adj) {
      if (t.node.v !== op.v) err(`${op.v} and ${t.node.v} together need parentheses`);
      noLead(t); i++; args.push(level(L + 1));
    }
    return mkList([op, ...args]);
  };
  const alt = (formTok) => {
    const t = raw();
    return t && t.k === '|' && (t.line === toks[i - 1].line || (t.first && t.col === formTok.col));
  };
  const rowStart = (t, nx) => nx && nx !== END && (t.node.v === 'mutual' ? nx.k === ':' : startsExpr(nx));
  const operand = () => {
    const t = peek();
    if (t.k === '(') { i++; free++; const lead = raw().lead; raw().lead = []; const e = expr(); if (lead.length || toks[i - 1].trail) { e.lead = lead; claim(e); } const c = expect(')'); noLead(c); free--; return e; }
    if (t.k === '[') { i++; const [xs, dg] = elems(']'); const n = mkList(xs); n.dangle = dg; return n; }
    if (t.k !== 'atom') err('expected an expression');
    const nx = toks[i + 1] && !(free === 0 && toks[i + 1].first) ? toks[i + 1] : END;
    if (isRowKw(t.node) && rowStart(t, nx)) return rowP(t);
    i++;
    if (nx.k === '(' && nx.adj) {
      i++; const [xs, dg] = elems(')');
      if (t.node.v === 'fn' && peek().k === ':' && !dg.length) { i++; const body = blockOf(t, null); return mkList([t.node, mkList(xs), ...body]); }
      const n = mkList([t.node, ...xs]); n.dangle = dg; return n;
    }
    return t.node;
  };
  const header = (t, arrow) => {
    const name = expect('atom'); if (!raw() || !raw().adj) err('expected ('); i++;
    const [ps, dg] = elems(')'); if (dg.length) throw new Unhosted('comment before ) of a header');
    const out = [name.node, mkList(ps)];
    if (arrow) { if (!isAtom(peek(), '->')) err('expected ->'); i++; out.push(expr()); }
    return out;
  };
  // an `if` after its keyword (`if` or `elif`, the token t), in the column of its `if`
  const ifP = (t, col) => {
    const c = expr(); expect(':');
    const then = blockOf(t, null), e = raw();
    if (!(e && isAtom(e) && (e.node.v === 'else' || e.node.v === 'elif') && (e.line === toks[i - 1].line || (e.first && e.col === col)))) err('expected else');
    const lead = e.lead; e.lead = []; i++;
    if (e.node.v === 'elif') { const inner = ifP(e, col); inner.lead = lead; return mkList([mk('sym', 'if'), c, ...then, inner]); }
    if (!raw() || raw().k !== ':') err('expected :');
    i++;
    const els = blockOf(e, null);
    els[0].lead = [...lead, ...els[0].lead];
    return mkList([mk('sym', 'if'), c, ...then, ...els]);
  };
  const rowP = (t) => {
    i++;
    const h = mk('sym', SX[t.node.v]);
    switch (h.v) {
      case 'defun': { const hd = header(t, true); expect(':'); return mkList([h, ...hd, ...blockOf(t, null)]); }
      case 'defthm': case 'deftest': case 'defprop': { const hd = header(t, false); expect(':'); return mkList([h, ...hd, ...blockOf(t, null)]); }
      case 'deftype': {
        const out = [h, expr()];
        while (alt(t)) { const bar = raw(), lead = bar.lead; bar.lead = []; i++; const c = expr(); c.lead = lead; claim(c); out.push(c); }
        if (out.length < 3) err('expected |');
        return mkList(out);
      }
      case 'defalias': { const a = expr(); expect(':'); return mkList([h, a, ...blockOf(t, null)]); }
      case 'defconstant': {
        const out = [h, expect('atom').node];
        if (isAtom(peek(), '->')) { i++; out.push(expr()); }
        expect(':'); return mkList([...out, ...blockOf(t, null)]);
      }
      case 'definterface': { const a = expr(); expect(':'); return mkList([h, a, ...blockOf(t, 'member')]); }
      case 'defimpl': { const a = expr(), b = expr(); expect(':'); return mkList([h, a, b, ...blockOf(t, 'member')]); }
      case 'mutual': expect(':'); return mkList([h, ...blockOf(t, null)]);
      case 'if': return ifP(t, t.col);
      case 'match': {
        const out = [h, expr()];
        while (alt(t)) {
          const bar = raw(), lead = bar.lead; bar.lead = []; i++;
          const pat = expr(); expect(':');
          const c = mkList([pat, ...blockOf(bar, null)]); c.lead = lead; claim(c); out.push(c);
        }
        if (out.length < 3) err('expected |');
        return mkList(out);
      }
      case 'let': {
        const bs = [];
        for (;;) {
          const name = expect('atom'); if (!isAtom(peek(), ':=')) err('expected :='); i++;
          bs.push(mkList([name.node, expr()]));
          if (peek().k === ',') { i++; itemStart = i; continue; }
          break;
        }
        expect(':');
        return mkList([h, mkList(bs), ...blockOf(t, null)]);
      }
    }
    err('unknown form');
  };
  const out = { rest: doc.rest, items: [], dangle };
  while (i < toks.length) {
    const t = raw();
    if (!t.first || t.col !== 0) err('expected a form at the start of a line');
    free = 0;
    out.items.push(...itemLine(null));
  }
  for (const t of toks) if (t.lead.length) throw new Unhosted(`comment before a token that starts no item, at ${t.line}`);
  for (const t of toks) if (t.trail && !hasTrail(out, t.trail)) throw new Unhosted(`comment after a token that ends no item, at ${t.line}`);
  return swapDoc(out);
}
function hasTrail(doc, c) {
  const walk = (n) => n.trail === c || n.dangle?.includes(c) || (isList(n) && n.items.some(walk));
  return doc.items.some(walk);
}

// ------------------------------------------------------------------- commands
export function convert(src, to) {
  const doc = syntaxOf(src) === 'pythonic' ? readP(src) : readS(src);
  return to === 'pythonic' ? showP(doc) : showS(doc);
}
// the chunks of a file: a spec file holds many cases, some unreadable on purpose
function chunks(src, file) {
  if (!file.endsWith('.canon') || !/^;;;; case /m.test(src)) return [src];
  return src.split(/^(?=;;;; case |;;; file )/m);
}
function corpus(files) {
  const n = { chunks: 0, unreadable: 0, tree: 0, fmt: 0, full: 0, unhosted: 0 }; const fails = [];
  for (const file of files) {
    for (const chunk of chunks(readFileSync(file, 'utf8'), file)) {
      let doc;
      try { doc = readS(chunk); } catch (e) { n.unreadable++; continue; }
      n.chunks++;
      const where = `${file}: ${chunk.slice(0, 60).split('\n')[0]}`;
      try {
        // the tree: sexpr -> pythonic -> sexpr, and pythonic text is a fixed point
        const bare = { rest: doc.rest, items: doc.items.map(strip), dangle: [] };
        const py = showP(bare), back = readP(py);
        if (!(back.items.length === bare.items.length && back.items.every((x, k) => same(x, bare.items[k])))) throw new Error('tree differs');
        if (showP(back) !== py) throw new Error('pythonic text is not a fixed point');
        if (showS(readS(showS(bare))) !== showS(bare)) throw new Error('sexpr text is not a fixed point');
        n.tree++;
        // the sexpr formatter keeps every comment
        const sx = showS(doc), again = readS(sx);
        if (!(again.items.length === doc.items.length && again.items.every((x, k) => same(x, doc.items[k])) && JSON.stringify(again.dangle) === JSON.stringify(doc.dangle))) throw new Error('sexpr formatter changed the model');
        n.fmt++;
        // with comments
        try {
          const pyc = showP(doc), backc = readP(pyc);
          if (!(backc.items.length === doc.items.length && backc.items.every((x, k) => same(x, doc.items[k])) && JSON.stringify(backc.dangle) === JSON.stringify(doc.dangle))) throw new Error('model with comments differs');
          if (showS(backc) !== sx) throw new Error('sexpr text differs after the round trip');
          n.full++;
        } catch (e) { if (e instanceof Unhosted) n.unhosted++; else throw e; }
      } catch (e) { fails.push(`${where}\n    ${e.message}`); }
    }
  }
  console.log(JSON.stringify(n));
  for (const f of fails.slice(0, 15)) console.log('FAIL ' + f);
  console.log(fails.length ? `${fails.length} failed` : 'all round trips agree');
  return fails.length ? 1 : 0;
}

const [cmd, ...args] = process.argv.slice(2);
if (cmd === 'to-pythonic' || cmd === 'to-sexpr') process.stdout.write(convert(readFileSync(args[0], 'utf8'), cmd.slice(3)));
else if (cmd === 'fmt') { const src = readFileSync(args[0], 'utf8'); process.stdout.write(convert(src, syntaxOf(src))); } else if (cmd === 'corpus') process.exit(corpus(args));
