// A small evaluator for program-mode Lisp, used to run macros (defmacro) and
// the functions they call. It is not part of the trusted base: a macro only
// produces forms, and what it produces is then processed (and proved) like
// anything typed by the user.
//
// Values: symbols are JS strings (upcased; keywords start with ':'), NIL and
// T are the symbols 'NIL' and 'T', integers are JS numbers, other atoms are
// as produced by the reader ({str}, {char}, {num, den}), and conses are Cons.

import { fail } from './prover.js';

export class Cons {
  constructor(car, cdr) { this.car = car; this.cdr = cdr; }
}
const NIL = 'NIL', T = 'T';
/** The ACL2 state and logical world, as opaque tokens (only make-event code sees them). */
export const STATE = { token: 'STATE' }, WORLD = { token: 'WORLD' };
const isCons = (x) => x instanceof Cons;
const truthy = (x) => x !== NIL;
const bool = (b) => (b ? T : NIL);
const isSym = (x) => typeof x === 'string';
const isStr = (x) => typeof x === 'object' && x !== null && x.str !== undefined;
const isNum = (x) => typeof x === 'number' || (typeof x === 'object' && x !== null && x.num !== undefined);

/** Reader s-expression -> value. */
export function fromSexp(s) {
  if (Array.isArray(s)) {
    let v = s.tail !== undefined ? fromSexp(s.tail) : NIL;
    for (let i = s.length - 1; i >= 0; i--) v = new Cons(fromSexp(s[i]), v);
    return v;
  }
  if (typeof s === 'object' && s.num !== undefined && !s.den) return s.num;
  return s;
}
/** Value -> reader s-expression. */
export function toSexp(v) {
  if (isCons(v)) {
    const out = [];
    while (isCons(v)) { out.push(toSexp(v.car)); v = v.cdr; }
    if (v !== NIL) out.tail = toSexp(v);
    return out;
  }
  if (typeof v === 'number') return { num: v };
  return v;
}
export function list(...xs) { let v = NIL; for (let i = xs.length - 1; i >= 0; i--) v = new Cons(xs[i], v); return v; }
function toArray(v, what = 'list') {
  const out = [];
  while (isCons(v)) { out.push(v.car); v = v.cdr; }
  if (v !== NIL) fail(`${what}: expected a true list`);
  return out;
}
const car = (x) => (isCons(x) ? x.car : x === NIL ? NIL : fail(`car of a non-list: ${show(x)}`));
const cdr = (x) => (isCons(x) ? x.cdr : x === NIL ? NIL : fail(`cdr of a non-list: ${show(x)}`));

export function show(v) {
  if (isCons(v)) {
    const parts = [];
    while (isCons(v)) { parts.push(show(v.car)); v = v.cdr; }
    return `(${parts.join(' ')}${v !== NIL ? ' . ' + show(v) : ''})`;
  }
  if (typeof v === 'number') return String(v);
  if (isStr(v)) return JSON.stringify(v.str);
  if (typeof v === 'object' && v.char !== undefined) return `#\\${String.fromCodePoint(v.char)}`;
  if (typeof v === 'object' && v.num !== undefined) return `${v.num}/${v.den}`;
  return String(v).toLowerCase();
}

function equal(a, b) {
  if (a === b) return true;
  if (isCons(a) && isCons(b)) return equal(a.car, b.car) && equal(a.cdr, b.cdr);
  if (isStr(a) && isStr(b)) return a.str === b.str;
  if (typeof a === 'object' && typeof b === 'object' && a && b) {
    if (a.char !== undefined) return a.char === b.char;
    if (a.num !== undefined) return a.num === b.num && a.den === b.den;
  }
  return false;
}
const num = (x, f) => (typeof x === 'number' ? x : isNum(x) ? fail(`${f}: rationals are not supported by the macro evaluator`) : 0);
const symName = (x) => (x.startsWith(':') ? x.slice(1) : x);
const strOf = (x, f) => (isStr(x) ? x.str : isSym(x) ? symName(x) : fail(`${f}: expected a string, got ${show(x)}`));
const intern = (name, pkgSym) => (isSym(pkgSym) && pkgSym.startsWith(':') ? ':' + name : name);

function cxr(name) {
  const m = /^C([AD]{1,4})R$/.exec(name);
  if (!m) return null;
  const ops = m[1].split('').reverse();
  return (x) => ops.reduce((v, o) => (o === 'A' ? car(v) : cdr(v)), x);
}

// Built-in functions (all arguments evaluated).
const BUILTINS = {
  CONS: (a, b) => new Cons(a, b), CAR: car, CDR: cdr,
  LIST: (...xs) => list(...xs),
  'LIST*': (...xs) => { let v = xs.at(-1); for (let i = xs.length - 2; i >= 0; i--) v = new Cons(xs[i], v); return v; },
  APPEND: (...xs) => { if (!xs.length) return NIL; let v = xs.at(-1); for (let i = xs.length - 2; i >= 0; i--) { const a = toArray(xs[i], 'append'); for (let j = a.length - 1; j >= 0; j--) v = new Cons(a[j], v); } return v; },
  REVAPPEND: (a, b) => { for (const x of toArray(a, 'revappend')) b = new Cons(x, b); return b; },
  REVERSE: (a) => (isStr(a) ? { str: [...a.str].reverse().join('') } : list(...toArray(a, 'reverse').reverse())),
  LEN: (a) => { let n = 0; while (isCons(a)) { n++; a = a.cdr; } return n; },
  LENGTH: (a) => (isStr(a) ? a.str.length : BUILTINS.LEN(a)),
  NTH: (n, a) => { for (let i = 0; i < num(n, 'nth'); i++) a = cdr(a); return car(a); },
  NTHCDR: (n, a) => { for (let i = 0; i < num(n, 'nthcdr'); i++) a = cdr(a); return a; },
  FIRST: car, REST: cdr, SECOND: (a) => car(cdr(a)), THIRD: (a) => car(cdr(cdr(a))), FOURTH: (a) => car(cdr(cdr(cdr(a)))),
  LAST: (a) => { while (isCons(a) && isCons(a.cdr)) a = a.cdr; return a; },
  BUTLAST: (a, n = 1) => { const xs = toArray(a, 'butlast'); return list(...xs.slice(0, Math.max(0, xs.length - num(n, 'butlast')))); },
  TAKE: (n, a) => list(...Array.from({ length: num(n, 'take') }, (_, i) => BUILTINS.NTH(i, a))),
  'MEMBER-EQUAL': (x, a) => { while (isCons(a)) { if (equal(x, a.car)) return a; a = a.cdr; } return NIL; },
  'ASSOC-EQUAL': (x, a) => { while (isCons(a)) { if (isCons(a.car) && equal(x, a.car.car)) return a.car; a = a.cdr; } return NIL; },
  'STRIP-CARS': (a) => list(...toArray(a, 'strip-cars').map(car)),
  'STRIP-CDRS': (a) => list(...toArray(a, 'strip-cdrs').map(cdr)),
  'PAIRLIS$': (a, b) => { const xs = toArray(a), ys = toArray(b); return list(...xs.map((x, i) => new Cons(x, ys[i] ?? NIL))); },
  'REMOVE-DUPLICATES-EQUAL': (a) => { const out = []; for (const x of toArray(a)) if (!out.some((y) => equal(x, y))) out.push(x); return list(...out); },
  ATOM: (a) => bool(!isCons(a)), CONSP: (a) => bool(isCons(a)), LISTP: (a) => bool(isCons(a) || a === NIL),
  ENDP: (a) => bool(!isCons(a)), NULL: (a) => bool(a === NIL), NOT: (a) => bool(a === NIL),
  'TRUE-LISTP': (a) => { while (isCons(a)) a = a.cdr; return bool(a === NIL); },
  SYMBOLP: (a) => bool(isSym(a)), KEYWORDP: (a) => bool(isSym(a) && a.startsWith(':')),
  STRINGP: (a) => bool(isStr(a)), CHARACTERP: (a) => bool(typeof a === 'object' && a?.char !== undefined),
  INTEGERP: (a) => bool(typeof a === 'number'), NATP: (a) => bool(typeof a === 'number' && a >= 0),
  RATIONALP: (a) => bool(isNum(a)), 'ACL2-NUMBERP': (a) => bool(isNum(a)), BOOLEANP: (a) => bool(a === T || a === NIL),
  EQUAL: (a, b) => bool(equal(a, b)), EQ: (a, b) => bool(equal(a, b)), EQL: (a, b) => bool(equal(a, b)),
  '=': (a, b) => bool(num(a, '=') === num(b, '=')), '/=': (a, b) => bool(num(a, '/=') !== num(b, '/=')),
  '<': (a, b) => bool(num(a, '<') < num(b, '<')), '>': (a, b) => bool(num(a, '>') > num(b, '>')),
  '<=': (a, b) => bool(num(a, '<=') <= num(b, '<=')), '>=': (a, b) => bool(num(a, '>=') >= num(b, '>=')),
  '+': (...xs) => xs.reduce((s, x) => s + num(x, '+'), 0),
  '*': (...xs) => xs.reduce((s, x) => s * num(x, '*'), 1),
  '-': (a, ...xs) => (xs.length ? xs.reduce((s, x) => s - num(x, '-'), num(a, '-')) : -num(a, '-')),
  '1+': (a) => num(a, '1+') + 1, '1-': (a) => num(a, '1-') - 1,
  ZP: (a) => bool(!(typeof a === 'number' && a > 0)), NFIX: (a) => (typeof a === 'number' && a > 0 ? a : 0),
  MIN: (...xs) => Math.min(...xs.map((x) => num(x, 'min'))), MAX: (...xs) => Math.max(...xs.map((x) => num(x, 'max'))),
  FLOOR: (a, b) => Math.floor(num(a, 'floor') / num(b, 'floor')), MOD: (a, b) => { const m = num(b, 'mod'); return ((num(a, 'mod') % m) + m) % m; },
  'SYMBOL-NAME': (a) => ({ str: symName(isSym(a) ? a : fail(`symbol-name of ${show(a)}`)) }),
  'SYMBOL-PACKAGE-NAME': (a) => ({ str: isSym(a) && a.startsWith(':') ? 'KEYWORD' : 'ACL2' }),
  'INTERN-IN-PACKAGE-OF-SYMBOL': (s, sym) => intern(strOf(s, 'intern-in-package-of-symbol'), sym),
  INTERN: (s, pkg) => (strOf(pkg, 'intern') === 'KEYWORD' ? ':' : '') + strOf(s, 'intern'),
  'INTERN$': (s, pkg) => BUILTINS.INTERN(s, pkg),
  CONCATENATE: (ty, ...xs) => {
    if (ty === 'STRING') return { str: xs.map((x) => strOf(x, 'concatenate')).join('') };
    if (ty === 'LIST') return BUILTINS.APPEND(...xs, NIL);
    fail(`concatenate to ${show(ty)} is not supported`);
  },
  'STRING-APPEND': (a, b) => ({ str: strOf(a, 'string-append') + strOf(b, 'string-append') }),
  'STRING-UPCASE': (a) => ({ str: strOf(a, 'string-upcase').toUpperCase() }),
  'STRING-DOWNCASE': (a) => ({ str: strOf(a, 'string-downcase').toLowerCase() }),
  STRING: (a) => ({ str: strOf(a, 'string') }),
  SUBSEQ: (a, i, j) => ({ str: strOf(a, 'subseq').slice(num(i, 'subseq'), j === undefined || j === NIL ? undefined : num(j, 'subseq')) }),
  'CHAR-CODE': (c) => c.char, 'CODE-CHAR': (n) => ({ char: num(n, 'code-char') }),
  CHAR: (s, i) => ({ char: strOf(s, 'char').codePointAt(num(i, 'char')) }),
  EXPLODE: (s) => list(...[...strOf(s, 'explode')].map((ch) => ({ char: ch.codePointAt(0) }))),
  IMPLODE: (l) => ({ str: toArray(l).map((c) => String.fromCodePoint(c.char)).join('') }),
  COERCE: (x, ty) => {
    if (ty === 'LIST') return BUILTINS.EXPLODE(x);
    if (ty === 'STRING') return BUILTINS.IMPLODE(x);
    fail(`coerce to ${show(ty)} is not supported`);
  },
  'PACKN-POS': (parts, sym) => intern(toArray(parts).map((p) => (typeof p === 'number' ? String(p) : strOf(p, 'packn-pos'))).join(''), sym),
  PACKN: (parts) => BUILTINS['PACKN-POS'](parts, 'ACL2'),
  CW: () => NIL,
  'HARD-ERROR': (ctx, msg) => fail(`${show(ctx)}: ${isStr(msg) ? msg.str : show(msg)}`),
  IDENTITY: (x) => x,
};
for (const [a, b] of [['MEMBER', 'MEMBER-EQUAL'], ['MEMBER-EQ', 'MEMBER-EQUAL'], ['ASSOC', 'ASSOC-EQUAL'], ['ASSOC-EQ', 'ASSOC-EQUAL'], ['REMOVE-DUPLICATES', 'REMOVE-DUPLICATES-EQUAL'], ['REMOVE-DUPLICATES-EQ', 'REMOVE-DUPLICATES-EQUAL']]) BUILTINS[a] = BUILTINS[b];

/**
 * The evaluator. `ctx` provides the user's definitions:
 *   ctx.macro(name)    -> {params, body} or undefined
 *   ctx.function(name) -> {formals, body} or undefined   (program or logic mode)
 */
export class Evaluator {
  constructor(ctx) { this.ctx = ctx; this.steps = 0; this.limit = 2e6; }

  eval(x, env = new Map()) {
    if (++this.steps > this.limit) fail('macro evaluation took too many steps (does a macro or function loop?)');
    if (isSym(x)) {
      if (x === NIL || x === T || x.startsWith(':')) return x;
      if (env.has(x)) return env.get(x);
      const k = this.ctx.constant?.(x);
      if (k !== undefined) return k;
      fail(`unbound variable ${x.toLowerCase()} in a macro body`);
    }
    if (!isCons(x)) return x;
    const [f, ...args] = toArray(x, 'form');
    const ev = (y) => this.eval(y, env);
    switch (f) {
      case 'QUOTE': return args[0];
      case 'IF': return truthy(ev(args[0])) ? ev(args[1]) : args.length > 2 ? ev(args[2]) : NIL;
      case 'WHEN': return truthy(ev(args[0])) ? this.progn(args.slice(1), env) : NIL;
      case 'UNLESS': return truthy(ev(args[0])) ? NIL : this.progn(args.slice(1), env);
      case 'AND': { let v = T; for (const a of args) { v = ev(a); if (!truthy(v)) return NIL; } return v; }
      case 'OR': { for (const a of args) { const v = ev(a); if (truthy(v)) return v; } return NIL; }
      case 'COND':
        for (const cl of args) {
          const [test, ...body] = toArray(cl, 'cond clause');
          const v = ev(test);
          if (truthy(v)) return body.length ? this.progn(body, env) : v;
        }
        return NIL;
      case 'CASE': {
        const v = ev(args[0]);
        for (const cl of args.slice(1)) {
          const [keys, ...body] = toArray(cl, 'case clause');
          if (keys === 'OTHERWISE' || keys === T || (isCons(keys) ? toArray(keys).some((k) => equal(k, v)) : equal(keys, v))) return this.progn(body, env);
        }
        return NIL;
      }
      case 'LET': case 'LET*': {
        const inner = new Map(env);
        for (const b of toArray(args[0], 'let bindings')) {
          const [name, val] = isCons(b) ? toArray(b) : [b, NIL];
          inner.set(name, val === undefined ? NIL : this.eval(val, f === 'LET' ? env : inner));
        }
        return this.progn(args.slice(1).filter((y) => !(isCons(y) && y.car === 'DECLARE')), inner);
      }
      case 'PROGN': return this.progn(args, env);
      case 'QUASIQUOTE': return this.quasi(args[0], env, 1);
      case 'ER': {
        // (er hard ctx "fmt" args...): only the format string is shown
        const msg = args[2];
        fail(`${show(args[1])}: ${isStr(msg) ? msg.str : show(msg)}`);
      }
      case 'MV': return list(...args.map(ev));
      case 'MV-LET': {
        const vals = toArray(ev(args[1]), 'mv-let');
        const inner = new Map(env);
        toArray(args[0]).forEach((n, i) => inner.set(n, vals[i] ?? NIL));
        return this.progn(args.slice(2), inner);
      }
      case 'LAMBDA': fail('lambda is not supported in macro bodies');
      // the world, for make-event: (w state), (table-alist 'name world), (value x)
      case 'W': if (ev(args[0]) !== STATE) fail('w: expected state'); return WORLD;
      case 'TABLE-ALIST': {
        const name = ev(args[0]);
        if (ev(args[1]) !== WORLD) fail('table-alist: expected the world');
        return this.ctx.table?.(name) ?? NIL;
      }
      case 'VALUE': return list(NIL, ev(args[0]), STATE);
    }
    if (isCons(f) && f.car === 'LAMBDA') {
      const [, formals, ...body] = toArray(f);
      const inner = new Map();
      toArray(formals).forEach((n, i) => inner.set(n, ev(args[i])));
      return this.progn(body, inner);
    }
    if (!isSym(f)) fail(`bad function position: ${show(f)}`);
    const m = this.ctx.macro?.(f);
    if (m) return ev(this.expand(m, x));
    const fn = this.ctx.function?.(f);
    if (fn) {
      if (args.length !== fn.formals.length) fail(`${f.toLowerCase()} takes ${fn.formals.length} arguments`);
      const inner = new Map(fn.formals.map((p, i) => [p, ev(args[i])]));
      return this.eval(fn.body, inner);
    }
    const b = BUILTINS[f] ?? cxr(f);
    if (b) return b(...args.map(ev));
    fail(`the macro evaluator does not know the function ${f.toLowerCase()}`);
  }

  progn(forms, env) {
    let v = NIL;
    for (const y of forms) if (!(isCons(y) && y.car === 'DECLARE')) v = this.eval(y, env);
    return v;
  }

  quasi(x, env, depth) {
    if (!isCons(x)) return x;
    if (x.car === 'UNQUOTE') return depth === 1 ? this.eval(car(x.cdr), env) : list('UNQUOTE', this.quasi(car(x.cdr), env, depth - 1));
    if (x.car === 'QUASIQUOTE') return list('QUASIQUOTE', this.quasi(car(x.cdr), env, depth + 1));
    const items = [];
    let v = x;
    while (isCons(v)) {
      if (v.car === 'UNQUOTE' && depth === 1) break; // `(a . ,b)
      items.push(v.car);
      v = v.cdr;
    }
    let tail = isCons(v) ? this.eval(car(v.cdr), env) : v === NIL ? NIL : this.quasi(v, env, depth);
    for (let i = items.length - 1; i >= 0; i--) {
      const it = items[i];
      if (isCons(it) && it.car === 'UNQUOTE-SPLICING' && depth === 1) {
        tail = BUILTINS.APPEND(this.eval(car(it.cdr), env), tail);
      } else tail = new Cons(this.quasi(it, env, depth), tail);
    }
    return tail;
  }

  /** Expand one macro call `form` (a value) with macro `m`. */
  expand(m, form) {
    const env = bindLambdaList(m.params, cdr(form), form, this, m.name);
    return this.progn(m.body, env);
  }
}

/** Bind a macro lambda list: required, &optional, &rest/&body, &key, &whole. */
function bindLambdaList(params, args, whole, ev, name) {
  const env = new Map();
  const ps = toArray(params, 'lambda list');
  let mode = 'req', i = 0;
  let a = args;
  const keys = [];
  let restSeen = false;
  const nm = name.toLowerCase();
  while (i < ps.length) {
    const p = ps[i++];
    if (p === '&WHOLE') { env.set(ps[i++], whole); continue; }
    if (p === '&OPTIONAL' || p === '&KEY') { mode = p === '&KEY' ? 'key' : 'opt'; continue; }
    if (p === '&REST' || p === '&BODY') { env.set(ps[i++], a); restSeen = true; if (mode !== 'key') mode = 'afterRest'; continue; }
    if (p === '&ALLOW-OTHER-KEYS') continue;
    const [pname, pdefault] = isCons(p) ? toArray(p) : [p, undefined];
    if (mode === 'req') {
      if (!isCons(a)) fail(`${nm}: too few arguments`);
      env.set(pname, a.car); a = a.cdr;
    } else if (mode === 'opt') {
      if (isCons(a)) { env.set(pname, a.car); a = a.cdr; }
      else env.set(pname, pdefault === undefined ? NIL : ev.eval(pdefault, env));
    } else if (mode === 'key') keys.push([pname, pdefault]);
    else fail(`${nm}: bad lambda list`);
  }
  if (keys.length) {
    const given = new Map();
    let v = a;
    while (isCons(v)) {
      const k = v.car;
      if (!isSym(k) || !k.startsWith(':') || !isCons(v.cdr)) fail(`${nm}: expected keyword arguments, got ${show(v)}`);
      if (!given.has(k)) given.set(k, v.cdr.car);
      v = v.cdr.cdr;
    }
    for (const [pname, pdefault] of keys) {
      const k = ':' + pname;
      env.set(pname, given.has(k) ? given.get(k) : pdefault === undefined ? NIL : ev.eval(pdefault, env));
    }
    const known = new Set(keys.map(([p]) => ':' + p));
    for (const k of given.keys()) if (!known.has(k) && !ps.includes('&ALLOW-OTHER-KEYS')) fail(`${nm}: unknown keyword ${k.toLowerCase()}`);
  } else if (!restSeen && isCons(a)) fail(`${nm}: too many arguments`);
  return env;
}
