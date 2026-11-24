// The evaluator: runs core terms. Values are bigints (Nat, Int), booleans,
// strings, and constructor values {c, args}. Function and interface
// parameters are bound in a separate template environment.

import { CanonError } from './reader.js';
import { prune } from './types.js';

export class Interp {
  constructor(prog, { out = (s) => process.stdout.write(s), fuel = 1e8 } = {}) {
    this.prog = prog;
    this.out = out;
    this.fuel = fuel;
  }

  call(name, args, targs = new Map()) {
    const d = this.prog.defs.get(name);
    if (!d || !d.body) throw new CanonError(name, 'E017', `${name} is declared but has no definition yet`);
    if (d.body.k === 'native') return d.body.f(args.slice());
    const env = new Map();
    let vi = 0;
    const tenv = new Map();
    d.params.forEach((p) => {
      if (p.type.k === 'fn' || p.type.k === 'iface') tenv.set(p.name, targs.get(p.name));
      else env.set(p.name, args[vi++]);
    });
    return this.ev(d.body, env, tenv);
  }

  /** A template argument as a closure. */
  closure(t, env, tenv) {
    switch (t.k) {
      case 'def': return { k: 'def', name: t.name };
      case 'lam': return { k: 'lam', params: t.params, body: t.body, env, tenv };
      case 'tparam': case 'iparam': return tenv.get(t.name);
      case 'impl': return { k: 'impl', name: t.name };
    }
    throw new Error(`bad template argument ${t.k}`);
  }

  apply(f, args) {
    if (f.k === 'def') return this.call(f.name, args);
    if (f.k === 'native') return f.f(args);
    const env = new Map(f.env);
    f.params.forEach((p, k) => env.set(p, args[k]));
    return this.ev(f.body, env, f.tenv);
  }

  ev(e, env, tenv) {
    if (--this.fuel < 0) throw new CanonError('eval', 'E018', 'evaluation ran out of steps');
    switch (e.k) {
      case 'num': return e.value;
      case 'bool': return e.value;
      case 'str': return e.value;
      case 'var': {
        if (!env.has(e.name)) throw new CanonError('eval', 'E002', `${e.name} has no value`);
        return env.get(e.name);
      }
      case 'ctor': return { c: e.name, args: e.args.map((y) => this.ev(y, env, tenv)) };
      case 'if': return this.ev(e.c, env, tenv) ? this.ev(e.a, env, tenv) : this.ev(e.b, env, tenv);
      case 'let': { const env2 = new Map(env); env2.set(e.name, this.ev(e.value, env, tenv)); return this.ev(e.body, env2, tenv); }
      case 'match': {
        const v = this.ev(e.scrut, env, tenv);
        for (const cl of e.clauses) {
          const b = new Map(env);
          if (bind(cl.pat, v, b)) return this.ev(cl.body, b, tenv);
        }
        throw new CanonError('eval', 'E004', 'no case of a match applies');
      }
      case 'call': {
        const d = this.prog.defs.get(e.name);
        const targs = new Map();
        let ti = 0;
        for (const p of d.params) if (p.type.k === 'fn' || p.type.k === 'iface') targs.set(p.name, this.closure(e.targs[ti++], env, tenv));
        return this.call(e.name, e.args.map((y) => this.ev(y, env, tenv)), targs);
      }
      case 'tcall': return this.apply(tenv.get(e.param), e.args.map((y) => this.ev(y, env, tenv)));
      case 'icall': {
        const impl = tenv.get(e.param);
        if (!impl || impl.k !== 'impl') throw new CanonError('eval', 'E017', `${e.param}.${e.method} has no impl here`);
        return this.call(`${impl.name}.${e.method}`, e.args.map((y) => this.ev(y, env, tenv)));
      }
      case 'prim': return this.prim(e, env, tenv);
    }
    throw new Error(`cannot evaluate ${e.k}`);
  }

  prim(e, env, tenv) {
    const op = e.op;
    if (op === 'and') return this.ev(e.args[0], env, tenv) && this.ev(e.args[1], env, tenv);
    if (op === 'or') return this.ev(e.args[0], env, tenv) || this.ev(e.args[1], env, tenv);
    if (op === 'implies') return !this.ev(e.args[0], env, tenv) || this.ev(e.args[1], env, tenv);
    const a = e.args.map((y) => this.ev(y, env, tenv));
    const nat = prune(e.ty).name === 'Nat';
    switch (op) {
      case 'not': return !a[0];
      case '=': return equal(a[0], a[1]);
      case '+': return a[0] + a[1];
      case '*': return a[0] * a[1];
      case '-': { const r = a[0] - a[1]; return nat && r < 0n ? 0n : r; }
      case '/': return a[1] === 0n ? 0n : floorDiv(a[0], a[1]);
      case '%': return a[1] === 0n ? a[0] : a[0] - a[1] * floorDiv(a[0], a[1]);
      case '<': return a[0] < a[1];
      case '<=': return a[0] <= a[1];
      case '>': return a[0] > a[1];
      case '>=': return a[0] >= a[1];
      case '??': return a[0].c === 'some' ? a[0].args[0] : a[1];
      case 'size': return size(a[0]);
      case 'print': this.out((typeof a[0] === 'string' ? a[0] : showValue(a[0])) + '\n'); return { c: 'unit', args: [] };
    }
    throw new Error(`unknown primitive ${op}`);
  }
}

const floorDiv = (a, b) => {
  const q = a / b;
  return (a % b !== 0n && (a < 0n) !== (b < 0n)) ? q - 1n : q;
};

function bind(p, v, env) {
  if (p.k === 'wild') return true;
  if (p.k === 'pvar') { env.set(p.name, v); return true; }
  if (v.c !== p.name) return false;
  return p.args.every((q, k) => bind(q, v.args[k], env));
}

export function equal(a, b) {
  if (typeof a !== 'object' || typeof b !== 'object') return a === b;
  return a.c === b.c && a.args.every((x, k) => equal(x, b.args[k]));
}

/** The built-in size: the number of constructors (numbers, booleans and strings count 0). */
export function size(v) {
  if (typeof v !== 'object') return 0n;
  return v.args.reduce((s, x) => s + size(x), 1n);
}

/** A value as Canon source. */
export function valueSexp(v) {
  if (typeof v === 'bigint') return v;
  if (typeof v === 'boolean') return v ? 'true' : 'false';
  if (typeof v === 'string') return { str: v };
  if (v.c === 'cons' || v.c === 'nil') {
    const items = [];
    while (v.c === 'cons') { items.push(valueSexp(v.args[0])); v = v.args[1]; }
    return items.length ? ['list', ...items] : 'nil';
  }
  return v.args.length ? [v.c, ...v.args.map(valueSexp)] : v.c;
}

export function showValue(v) {
  const s = valueSexp(v);
  const sh = (x) => (Array.isArray(x) ? `(${x.map(sh).join(' ')})` : typeof x === 'object' ? JSON.stringify(x.str) : String(x));
  return sh(s);
}
