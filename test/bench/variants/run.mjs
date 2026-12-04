#!/usr/bin/env node
// Statement variants: each theorem of a benchmark rewritten into equivalent
// forms (its conclusion's sides exchanged, its variables renamed, its
// hypotheses reordered, its contrapositive, ..). A variant should prove where
// the theorem does; one that does not shows where the proof search depends on
// how the statement is written. See test/bench/README.md, "Statement variants".
//
//   node test/bench/variants/run.mjs                      the default targets
//   node test/bench/variants/run.mjs TARGET ..            a directory with defs.provable and props.provable
//                                                    (each property alone), or a file of theorems
//                                                    (the file up to the theorem, the theorem rewritten)
//   --only swap-concl,not-not    these variants only     --jobs N    N checks at once (default 8)
//   --defs                       also the definitions rewritten (directories only)
//   --keep DIR                   leave the generated files and provable's output in DIR
//   --bless                      rewrite test/bench/variants/known.tsv from this run
//
// Prints one line per variant that does not prove where the original does:
// target, variant, theorem, result. Exit status 1 when a line is not in
// test/bench/variants/known.tsv (the known failures; a ratchet).
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawn } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(HERE, '../../..');
const PROVABLE = process.env.PROVABLE || path.join(ROOT, 'src/provable/target/release/provable');
const DEFAULT = ['test/bench/isaplanner', 'test/bench/isaplanner/lemmas/A.provable', 'test/bench/isaplanner/lemmas/B.provable', 'test/bench/generalize/rev.provable', 'test/bench/store/types.provable', 'test/bench/stack/compile.provable', 'test/bench/stack/compile-nested.provable', 'test/bench/compiler/01-remove-one-armed-if.provable'];

// ---- reading and printing forms
function read(src) {
  let i = 0; const out = [];
  const ws = () => { for (;;) { while (i < src.length && /\s/.test(src[i])) i++; if (src[i] === ';') { while (i < src.length && src[i] !== '\n') i++; } else break; } };
  const form = () => {
    ws();
    if (src[i] === '(') { i++; const xs = []; for (;;) { ws(); if (i >= src.length) throw new Error('unbalanced'); if (src[i] === ')') { i++; return xs; } xs.push(form()); } }
    if (src[i] === '"') { let j = i + 1; while (src[j] !== '"') { if (src[j] === '\\') j++; j++; } const s = src.slice(i, j + 1); i = j + 1; return s; }
    if (src[i] === "'") { i++; return ['quote', form()]; }
    let j = i; while (j < src.length && !/[\s()]/.test(src[j])) j++;
    const s = src.slice(i, j); i = j; return s;
  };
  for (;;) { ws(); if (i >= src.length) break; out.push(form()); }
  return out;
}
const show = (x) => Array.isArray(x) ? (x[0] === 'quote' && x.length === 2 ? "'" + show(x[1]) : '(' + x.map(show).join(' ') + ')') : x;
const map = (x, f) => f(Array.isArray(x) ? x.map((c) => map(c, f)) : x);
const isOp = (x, op, n) => Array.isArray(x) && x[0] === op && (n === undefined || x.length === n + 1);
const onConcl = (b, f) => isOp(b, 'implies', 2) ? ['implies', b[1], onConcl(b[2], f)] : f(b);
const onHyps = (b, f) => isOp(b, 'implies', 2) ? ['implies', f(b[1]), onHyps(b[2], f)] : b;
const renamed = (t, name) => {
  if (t.rest.length) return false; // (its hints name the variables)
  const names = t.params.map((p) => p[0]).sort();
  const m = new Map(names.map((n, k) => [n, name(k, names.length)]));
  return { ...t, params: t.params.map((p) => [m.get(p[0]), p[1]]), body: map(t.body, (y) => typeof y === 'string' && m.has(y) ? m.get(y) : y) };
};

// ---- the variants of a theorem {name, params, body, rest}: the rewritten theorem, or false when it does not apply
const VARIANTS = {
  // the sides of the conclusion's equality exchanged
  'swap-concl': (t) => { let hit = false; const b = onConcl(t.body, (c) => isOp(c, '=', 2) ? (hit = true, ['=', c[2], c[1]]) : c); return hit && { ...t, body: b }; },
  // the sides of every equality in the hypotheses exchanged
  'swap-hyp-eq': (t) => { let hit = false; const b = onHyps(t.body, (h) => map(h, (x) => isOp(x, '=', 2) ? (hit = true, ['=', x[2], x[1]]) : x)); return hit && { ...t, body: b }; },
  // the hypotheses in the reverse order; and one implication per hypothesis
  'rev-hyps': (t) => { let hit = false; const b = onHyps(t.body, (h) => isOp(h, 'and') && h.length > 2 ? (hit = true, ['and', ...h.slice(1).reverse()]) : h); return hit && { ...t, body: b }; },
  'curry-hyps': (t) => isOp(t.body, 'implies', 2) && isOp(t.body[1], 'and') && t.body[1].length > 2 && { ...t, body: t.body[1].slice(1).reduceRight((acc, h) => ['implies', h, acc], t.body[2]) },
  // + and * with their operands exchanged
  'comm-arith': (t) => { let hit = false; const b = map(t.body, (x) => (isOp(x, '+', 2) || isOp(x, '*', 2)) ? (hit = true, [x[0], x[2], x[1]]) : x); return hit && { ...t, body: b }; },
  // (< a b) as (> b a); and as (not (>= a b))
  'flip-order': (t) => { let hit = false; const fl = { '<': '>', '<=': '>=', '>': '<', '>=': '<=' }; const b = map(t.body, (x) => Array.isArray(x) && x.length === 3 && fl[x[0]] ? (hit = true, [fl[x[0]], x[2], x[1]]) : x); return hit && { ...t, body: b }; },
  'neg-order': (t) => { let hit = false; const ng = { '<': '>=', '<=': '>', '>': '<=', '>=': '<' }; const b = map(t.body, (x) => Array.isArray(x) && x.length === 3 && ng[x[0]] ? (hit = true, ['not', [ng[x[0]], x[1], x[2]]]) : x); return hit && { ...t, body: b }; },
  // the parameters declared in the reverse order
  'rev-params': (t) => t.params.length > 1 && { ...t, params: [...t.params].reverse() },
  // the variables renamed, keeping and reversing their alphabetical order
  'rename-fwd': (t) => renamed(t, (k) => 'v' + String.fromCharCode(97 + k) + 'q'),
  'rename-rev': (t) => renamed(t, (k, n) => 'v' + String.fromCharCode(97 + n - 1 - k) + 'q'),
  // under a hypothesis that is true
  'true-hyp': (t) => !isOp(t.params[0][1], '->') && { ...t, body: ['implies', ['=', t.params[0][0], t.params[0][0]], t.body] },
  // the conclusion as (= concl true), and doubly negated
  'concl-eq-true': (t) => { let hit = false; const b = onConcl(t.body, (c) => !isOp(c, '=', 2) ? (hit = true, ['=', c, 'true']) : c); return hit && { ...t, body: b }; },
  'not-not': (t) => ({ ...t, body: onConcl(t.body, (c) => ['not', ['not', c]]) }),
  // the contrapositive (of the last hypothesis)
  'contrapos': (t) => {
    if (!(isOp(t.body, 'implies', 2) && !isOp(t.body[2], 'implies'))) return false;
    const [, h, c] = t.body;
    if (isOp(h, 'and') && h.length > 2) return { ...t, body: ['implies', ['and', ...h.slice(1, -1), ['not', c]], ['not', h[h.length - 1]]] };
    return { ...t, body: ['implies', ['not', c], ['not', h]] };
  },
};

// ---- equivalent rewrites of the definitions (each defun form)
const CONSTS = new Set(['nil', 'leaf', 'true', 'false']);
const plain = (p) => typeof p === 'string' ? CONSTS.has(p) : p.every((a) => typeof a === 'string') && p.slice(1).every((a) => !CONSTS.has(a) && !/^[0-9"]/.test(a));
const DEF_VARIANTS = {
  // a match's clauses in the reverse order (patterns of distinct constructors only)
  'match-rev': (d) => map(d, (x) => { if (isOp(x, 'match') && x.length > 3) { const cl = x.slice(2); const heads = cl.map((c) => Array.isArray(c[0]) ? c[0][0] : c[0]); if (cl.every((c) => Array.isArray(c) && c.length === 2 && plain(c[0])) && new Set(heads).size === cl.length) return ['match', x[1], ...cl.reverse()]; } return x; }),
  // (if c a b) as (if (not c) b a)
  'if-neg': (d) => map(d, (x) => isOp(x, 'if', 3) ? ['if', ['not', x[1]], x[3], x[2]] : x),
  // the sides of an equality test exchanged
  'test-eq-swap': (d) => map(d, (x) => isOp(x, 'if') && isOp(x[1], '=', 2) ? ['if', ['=', x[1][2], x[1][1]], ...x.slice(2)] : x),
  // (or a b) as (if a true b), (and a b) as (if a b false)
  'or-and-as-if': (d) => map(d, (x) => isOp(x, 'or', 2) ? ['if', x[1], 'true', x[2]] : isOp(x, 'and', 2) ? ['if', x[1], x[2], 'false'] : x),
};

// ---- generating the files to check
const args = process.argv.slice(2);
const opt = (n) => { const i = args.indexOf(n); return i < 0 ? undefined : args.splice(i, 2)[1]; };
const flag = (n) => { const i = args.indexOf(n); if (i < 0) return false; args.splice(i, 1); return true; };
const only = opt('--only')?.split(','); const jobs = Number(opt('--jobs') || 8); const keep = opt('--keep');
const withDefs = flag('--defs'); const bless = flag('--bless');
const targets = args.length ? args : DEFAULT;
const work = keep ? path.resolve(keep) : fs.mkdtempSync(path.join(os.tmpdir(), 'provable-variants-'));
const chosen = Object.entries({ orig: (t) => t, ...VARIANTS }).filter(([v]) => v === 'orig' || !only || only.includes(v));
const thm = (f) => f[0] === 'defthm' && Array.isArray(f[2]) && f[2].length && f[2].every(Array.isArray) ? { name: f[1], params: f[2], body: f[3], rest: f.slice(4) } : null;
const unthm = (t) => show(['defthm', t.name, t.params, t.body, ...t.rest]);
const runs = []; // {target, variant, name, dir, file}
for (const target of targets) {
  const abs = path.resolve(ROOT, target); const tag = path.relative(ROOT, abs).replace(/[\/.]/g, '_');
  if (fs.statSync(abs).isDirectory()) {
    const defs = fs.readFileSync(path.join(abs, 'defs.provable'), 'utf8');
    const thms = read(fs.readFileSync(path.join(abs, 'props.provable'), 'utf8')).map(thm).filter(Boolean);
    const emit = (variant, defsText, f) => {
      const dir = path.join(work, tag, variant); fs.mkdirSync(dir, { recursive: true });
      fs.writeFileSync(path.join(dir, 'defs.provable'), defsText);
      for (const t of thms) { const u = f(t); if (u) { fs.writeFileSync(path.join(dir, t.name + '.provable'), `(import "defs.provable")\n${unthm(u)}\n`); runs.push({ target, variant, name: t.name, dir, file: t.name + '.provable' }); } }
    };
    for (const [v, f] of chosen) emit(v, defs, f);
    if (withDefs) for (const [v, f] of Object.entries(DEF_VARIANTS)) emit('defs-' + v, read(defs).map((d) => show(d[0] === 'defun' ? f(d) : d)).join('\n') + '\n', (t) => t);
  } else {
    const src = fs.readFileSync(abs, 'utf8'); const forms = read(src); const ext = path.extname(abs);
    const head = src.startsWith('#lang') ? src.split('\n')[0] + '\n' : '';
    for (const [v, f] of chosen) {
      const dir = path.join(work, tag, v, 'x'); fs.mkdirSync(dir, { recursive: true });
      // (the files it may import: its directory's, and defs.provable above it)
      for (const e of fs.readdirSync(path.dirname(abs))) if (e !== path.basename(abs) && /\.(provable|lisp)$/.test(e)) fs.copyFileSync(path.join(path.dirname(abs), e), path.join(dir, e));
      const up = path.join(path.dirname(abs), '..', 'defs.provable'); if (fs.existsSync(up)) fs.copyFileSync(up, path.join(dir, '..', 'defs.provable'));
      forms.forEach((fm, k) => {
        const t = thm(fm); const u = t && f(t); if (!u) return;
        fs.writeFileSync(path.join(dir, t.name + ext), head + forms.slice(0, k).map(show).join('\n') + '\n' + unthm(u) + '\n');
        runs.push({ target, variant: v, name: t.name, dir, file: t.name + ext });
      });
    }
  }
}

// ---- checking them
const TIMEOUT = Number(process.env.TIMEOUT || 120) * 1000;
const check = (r) => new Promise((done) => {
  const p = spawn(PROVABLE, ['check', r.file], { cwd: r.dir, stdio: ['ignore', 'pipe', 'pipe'] });
  let out = '', err = ''; p.stdout.on('data', (d) => out += d); p.stderr.on('data', (d) => err += d);
  const timer = setTimeout(() => { r.result = 'timeout'; p.kill('SIGKILL'); }, TIMEOUT);
  p.on('close', () => {
    clearTimeout(timer);
    const n = r.name.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'); const has = (w) => new RegExp(`\\(${w} ${n}([ )\\n]|$)`).test(out);
    r.result ??= has('false') ? 'false' : has('proven') ? 'proven' : /panicked/.test(err) ? 'panic' : has('error') ? 'error' : 'open';
    if (keep) fs.writeFileSync(path.join(r.dir, r.file + '.out'), out + err);
    done();
  });
});
let next = 0;
await Promise.all(Array.from({ length: jobs }, async () => { while (next < runs.length) await check(runs[next++]); }));

// ---- the variants that do not prove where the original does
const orig = new Map(runs.filter((r) => r.variant === 'orig').map((r) => [r.target + ' ' + r.name, r.result]));
const lines = runs.filter((r) => r.variant !== 'orig' && orig.get(r.target + ' ' + r.name) === 'proven' && r.result !== 'proven')
  .map((r) => [r.target, r.variant, r.name, r.result].join('\t')).sort();
const knownFile = path.join(HERE, 'known.tsv');
if (bless) fs.writeFileSync(knownFile, lines.map((l) => l + '\n').join(''));
const known = new Set(fs.existsSync(knownFile) ? fs.readFileSync(knownFile, 'utf8').split('\n').filter(Boolean).map((l) => l.split('\t').slice(0, 3).join('\t')) : []);
const isKnown = (l) => known.has(l.split('\t').slice(0, 3).join('\t'));
for (const l of lines) console.log(l + (isKnown(l) ? '\t(known)' : ''));
const total = runs.filter((r) => r.variant !== 'orig' && orig.get(r.target + ' ' + r.name) === 'proven').length;
const fresh = lines.filter((l) => !isKnown(l)).length;
const panics = runs.filter((r) => r.result === 'panic');
for (const r of panics) console.log(['PANIC', r.target, r.variant, r.name].join('\t'));
console.log(`variants: ${total - lines.length} of ${total} prove as their theorems do; ${lines.length} do not (${fresh} not in known.tsv)${keep ? '' : ''}`);
if (!keep) fs.rmSync(work, { recursive: true, force: true });
process.exit(fresh || panics.length ? 1 : 0);
