#!/usr/bin/env node
// The suggestion benchmark (test/bench/suggest/README.md): for each case of
// cases.tsv, a theorem that fails because a helper lemma was deleted,
//   hit    a suggestion is the deleted lemma, or the same up to names and
//          the order of an equation's sides: top (the first) / any / no;
//   top    accepting the first suggestion makes the theorem prove: yes / no;
//   file   accepting the first suggestion of the first open theorem, again
//          for up to 3 rounds, makes the whole file prove with mm0-c's
//          verdict: the round it did (1, 2, 3) / no.
//
//   node test/bench/suggest/run.mjs [--mode fast|full|advise] [--provable PATH] [--cases A,B] [--gate] [--out FILE]
//
// --mode fast: the suggestions of a normal check, as printed (the default);
// full: those of `provable check --suggest full`, ranked by what was checked;
// advise: `provable advise`'s edit. --provable runs another binary (an older one,
// for the before/after numbers; its suggestions are read as printed).
// --gate: only the cases marked for the gate (test/bench/suggest/gate.txt), in
// full mode, against test/bench/baseline/suggest.tsv: a case whose top or file
// was yes there may not become no (a ratchet). Prints a TSV, then a summary.

import { readFileSync, writeFileSync, rmSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { dirname, join, resolve, basename } from 'node:path';
import { fileURLToPath } from 'node:url';
import { readAll } from '../../../apps/web/forms.js';
import { addHint, addLemma, apply } from '../../../apps/web/suggest.js';

// (s-expressions as test/spec.mjs reads them: atoms as strings, strings as {str})
function readSexps(text) {
  const out = [];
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
    const c = text[i];
    if (c === '(') {
      i++;
      const items = [];
      for (;;) {
        skip();
        if (i >= text.length) throw new Error('unclosed (');
        if (text[i] === ')') { i++; return items; }
        items.push(one());
      }
    }
    if (c === ')') throw new Error('unexpected )');
    if (c === '"') {
      let j = i + 1, s = '';
      while (j < text.length && text[j] !== '"') { if (text[j] === '\\') j++; s += text[j++]; }
      i = j + 1;
      return { str: s };
    }
    let j = i;
    while (j < text.length && !/[\s()";]/.test(text[j])) j++;
    const atom = text.slice(i, j);
    i = j;
    return atom;
  };
  for (;;) { skip(); if (i >= text.length) return out; out.push(one()); }
}

function show(x) {
  if (Array.isArray(x)) return `(${x.map(show).join(' ')})`;
  if (typeof x === 'object') return JSON.stringify(x.str);
  return x;
}

const here = dirname(fileURLToPath(import.meta.url));
const root = resolve(here, '../../..');
const arg = (k, d) => { const i = process.argv.indexOf(k); return i < 0 ? d : process.argv[i + 1]; };
const GATE = process.argv.includes('--gate');
const MODE = arg('--mode', GATE ? 'full' : 'fast');
const PROVABLE = resolve(arg('--provable', process.env.PROVABLE ?? join(root, 'src/provable/target/release/provable')));
const casesDir = join(here, 'cases');

const rows = readFileSync(join(here, 'cases.tsv'), 'utf8').trim().split('\n').slice(1).map((l) => {
  const [id, theorem, lemma, source, statement, defthm] = l.split('\t');
  return { id, theorem, lemma, source, statement, defthm };
});
let cases = rows;
const only = arg('--cases');
if (only) cases = rows.filter((r) => only.split(',').includes(r.id));
if (GATE) {
  const g = readFileSync(join(here, 'gate.txt'), 'utf8').split('\n').map((s) => s.trim()).filter((s) => s && !s.startsWith('#'));
  cases = rows.filter((r) => g.includes(r.id));
}

function run(args, file) {
  const t0 = Date.now();
  const r = spawnSync(PROVABLE, [...args], { cwd: dirname(file), encoding: 'utf8', timeout: 600_000 });
  return { out: r.stdout ?? '', ms: Date.now() - t0 };
}

const head = (x) => (Array.isArray(x) && typeof x[0] === 'string' ? x[0] : null);
const get = (l, k) => { const i = l.indexOf(k); return i < 0 ? null : l[i + 1]; };

/** The statement up to the names of its parameters, and the order of an equation's sides. */
function canonical(params, stmt) {
  const names = new Map();
  const ps = new Set(params.map((p) => p[0]));
  const walk = (x) => Array.isArray(x) ? x.map(walk) : (typeof x === 'string' && ps.has(x) ? (names.has(x) || names.set(x, `?${names.size}`), names.get(x)) : x);
  const body = walk(stmt);
  return show(body);
}
function variants(params, stmt) {
  const out = [canonical(params, stmt)];
  const turn = (x) => {
    if (head(x) === 'implies') return ['implies', x[1], turn(x[2])];
    if (head(x) === '=') return ['=', x[2], x[1]];
    return x;
  };
  out.push(canonical(params, turn(stmt)));
  return out;
}
const same = (d1, d2) => { const a = variants(d1[2], d1[3]); return variants(d2[2], d2[3]).some((v) => a.includes(v)); };
// (an instance of the lemma, d2: its statement with its parameters for terms, as a narrower lemma)
function instance(d1, d2) {
  const vars = new Set(d2[2].map((p) => p[0]));
  const b = new Map();
  const m = (p, x) => {
    if (typeof p === "string" && vars.has(p)) { const k = show(x); if (b.has(p)) return b.get(p) === k; b.set(p, k); return true; }
    if (Array.isArray(p)) return Array.isArray(x) && p.length === x.length && p.every((q, i) => m(q, x[i]));
    return show(p) === show(x);
  };
  const turn = (x) => (head(x) === "=" ? ["=", x[2], x[1]] : x);
  return m(d2[3], d1[3]) || (b.clear(), m(turn(d2[3]), d1[3]));
}

/** The suggestions for theorem `name` in a check's output, best first: [{kind, defthm (sexp), text, goal, key, value, rank}]. */
function suggestionsOf(out, name) {
  const list = [];
  for (const x of readSexps(out)) {
    if (head(x) !== 'checkpoint' || x[1] !== name) continue;
    for (const s of get(x, ':suggest') ?? []) {
      const c = get(s, ':checked');
      const rank = !c ? 9 : (c.includes('makes-theorem-prove') ? 0 : c.includes('clears-checkpoint') ? 2 : 4) + (c.includes('needs-proof') ? 1 : 0);
      if (head(s) === 'lemma') list.push({ kind: 'lemma', defthm: s[1], text: show(s[1]), rank });
      else if (head(s) === 'hint') list.push({ kind: 'hint', goal: s[1][0].str, key: s[1][1], value: show(s[1][2]), rank });
    }
  }
  // (a full check's ranking, across the checkpoints; else as printed)
  return MODE === 'full' ? list.map((s, i) => [s, i]).sort((a, b) => a[0].rank - b[0].rank || a[1] - b[1]).map(([s]) => s) : list;
}

/** The first open theorem of a check, and whether all is proven with the verdict. */
function status(out) {
  const g = readSexps(out).find((x) => head(x) === 'gate');
  const open = (g ?? []).slice(2).find((l) => Array.isArray(l) && l[0] !== 'proven');
  return { open: open?.[1] ?? null, proven: /\(verdict \S+ PROVEN\)/.test(out) && !open };
}

/** The text with suggestion `s` for theorem `name` accepted. */
function accept(text, name, s) {
  const item = readAll(text).find((x) => x.kind === 'list' && x.items[0]?.text === 'defthm' && x.items[1]?.text === name);
  if (!item) return null;
  const e = s.kind === 'lemma' ? addLemma(text, item.start, s.text) : addHint(text, item.start, s.goal, s.key, s.value);
  return e ? apply(text, e) : null;
}

/** The suggestions of one check of `text` for its first open theorem (by the mode). */
function suggest(text, file, name) {
  writeFileSync(file, text);
  if (MODE === 'advise') {
    const r = run(['advise', basename(file), name], file);
    const x = readSexps(r.out).find((y) => head(y) === 'advise');
    const list = [];
    for (const e of (x ?? []).slice(2)) {
      if (head(e) === 'lemma') list.push({ kind: 'lemma', defthm: e[1], text: show(e[1]) });
      if (head(e) === 'lemmas') list.push({ kind: 'lemmas', defthms: e.slice(1).filter((d) => head(d) === 'defthm') });
      if (head(e) === 'hint') list.push({ kind: 'hint', goal: e[1][0].str, key: e[1][1], value: show(e[1][2]) });
    }
    return { list, ms: r.ms };
  }
  const r = run(['check', basename(file), ...(MODE === 'full' ? ['--suggest', 'full'] : [])], file);
  return { list: suggestionsOf(r.out, name), ms: r.ms };
}

const results = [];
for (const c of cases) {
  const file = join(casesDir, `.run-${c.id}.provable`);
  const orig = readFileSync(join(casesDir, `${c.id}.provable`), 'utf8');
  const [lemma] = readSexps(c.defthm);
  let ms = 0;
  const s0 = suggest(orig, file, c.theorem);
  ms += s0.ms;
  const lemmasOf = (s) => s.kind === 'lemmas' ? s.defthms : s.kind === 'lemma' ? [s.defthm] : [];
  const hitAt = s0.list.findIndex((s) => lemmasOf(s).some((d) => same(d, lemma)));
  const inst = s0.list.some((s) => lemmasOf(s).some((d) => instance(d, lemma)));
  const hit = hitAt === 0 ? 'top' : hitAt > 0 ? 'any' : inst ? 'instance' : 'no';
  const acceptAll = (text, name, s) => s.kind === 'lemmas' ? s.defthms.reduce((t, d) => t && accept(t, name, { kind: 'lemma', text: show(d) }), text) : accept(text, name, s);
  // top: the first suggestion accepted, the theorem checked
  let top = 'no';
  if (s0.list.length) {
    const t1 = acceptAll(orig, c.theorem, s0.list[0]);
    if (t1) {
      writeFileSync(file, t1);
      const r = run(['check', basename(file)], file);
      ms += r.ms;
      if (new RegExp(`\\(proven ${c.theorem.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}[\\s)]`).test(r.out)) top = 'yes';
    }
  }
  // file: up to 3 rounds of accepting the first open theorem's first suggestion
  let fileOk = 'no';
  let text = orig;
  let first = s0;
  for (let round = 1; round <= 3; round++) {
    let open = c.theorem;
    let list = first?.list;
    if (!list) {
      writeFileSync(file, text);
      const r = run(['check', basename(file), '--verdict'], file);
      ms += r.ms;
      const st = status(r.out);
      if (st.proven) { fileOk = String(round - 1); break; }
      if (!st.open) break;
      open = st.open;
      const s = suggest(text, file, open);
      ms += s.ms;
      list = s.list;
    }
    first = null;
    if (!list.length) break;
    const t2 = acceptAll(text, open, list[0]);
    if (!t2) break;
    text = t2;
    writeFileSync(file, text);
    const r = run(['check', basename(file), '--verdict'], file);
    ms += r.ms;
    if (status(r.out).proven) { fileOk = String(round); break; }
  }
  rmSync(file, { force: true });
  const row = [c.id, hit, top, fileOk, (ms / 1000).toFixed(1)];
  results.push(row);
  console.log(row.join('\t'));
}
const n = results.length;
const count = (k, f) => results.filter((r) => f(r[k])).length;
const summary = `${MODE}${arg('--provable') ? ' (' + arg('--provable') + ')' : ''}: ${n} cases; deleted lemma suggested ${count(1, (v) => v === 'top' || v === 'any')} (first ${count(1, (v) => v === 'top')}; an instance of it ${count(1, (v) => v === 'instance')}); top suggestion proves the theorem ${count(2, (v) => v === 'yes')}; file proves within 3 rounds ${count(3, (v) => v !== 'no')}; ${results.reduce((a, r) => a + Number(r[4]), 0).toFixed(0)} s`;
console.error(summary);
const outFile = arg('--out');
if (outFile) writeFileSync(outFile, ['case\thit\ttop\tfile\tseconds', ...results.map((r) => r.join('\t'))].join('\n') + '\n');
if (GATE) {
  const base = readFileSync(join(root, 'test/bench/baseline/suggest.tsv'), 'utf8').trim().split('\n').slice(1).map((l) => l.split('\t'));
  const lost = [];
  for (const b of base) {
    const r = results.find((x) => x[0] === b[0]);
    if (!r) { lost.push(`${b[0]} (missing)`); continue; }
    if (b[2] === 'yes' && r[2] !== 'yes') lost.push(`${b[0]} top`);
    if (b[3] !== 'no' && r[3] === 'no') lost.push(`${b[0]} file`);
  }
  console.log(`suggest-bench: top proves ${count(2, (v) => v === 'yes')} of ${n}, file proves ${count(3, (v) => v !== 'no')} of ${n} (baseline ${base.filter((b) => b[2] === 'yes').length}, ${base.filter((b) => b[3] !== 'no').length})${lost.length ? '; LOST: ' + lost.join(' ') : ''}`);
  if (lost.length) process.exit(1);
  // (--bless: the results are the new baseline, when nothing was lost)
  if (process.argv.includes('--bless')) writeFileSync(join(root, 'test/bench/baseline/suggest.tsv'), ['case\thit\ttop\tfile', ...results.map((r) => r.slice(0, 4).join('\t'))].join('\n') + '\n');
}
