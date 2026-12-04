#!/usr/bin/env node
// Converts defprop + defproof to defthm (ADR 0003, plan task P1):
//
//   node test/bench/to-defthm.mjs [--bare] [-o DIR] FILE
//
// FILE and the .provable files it imports by relative path are read together, so
// a defproof in PROOF.provable for a defprop in SPEC.provable becomes one defthm. A
// theorem is placed where its proof was (after the lemmas the proof follows),
// and its defprop is removed from where it was stated.
//
// The steps that map become ACL2 hints on "Goal":
//   (induct)                 nothing (the waterfall inducts by itself)
//   (induct x), (induct (f ..))   :induct x, :induct (f ..)
//   (cases e)                :cases (e)
//   (use name), (auto name)  nothing: a proved theorem is a global rule
//   (use (name a ..))        :use ((:instance name (p a) ..)), p the parameters of name
//   (case pat ...) holding only bare names: nothing
// Anything else (have, ih, a step inside a case, ?, todo, a second induct, an
// instance of a property not found) is not converted: the defthm keeps the
// hints that map, the original proof is kept above it as a comment, and the
// theorem is listed as needing a person, with the reason, on stderr.
// A defproof with no defprop (a termination or impl obligation) is kept as it is.
// A `(declare ..)` is removed (M8: a function is defined before what uses it);
// a defun after it that calls a declared function (or such a defun) moves to
// FILE, after its imports, and a defprop with no defproof in a file that had a
// declare goes to the end of FILE: both after the code that defines them.
// A theorem whose right side contains an instance of its left side, which as
// a rewrite rule would loop, gets :rule-classes nil.
//
//   --bare   no :hints at all
//   -o DIR   write every converted file under DIR, at its path relative to the
//            files' common directory; without it the converted FILE goes to stdout
//            (and it is an error if an imported file changed)
//
// stderr: one line per theorem that needs a person, `person NAME: REASON`, then
// `converted N theorems: M mechanically, K need a person, J obligations kept`.

import { readFileSync, writeFileSync, mkdirSync, existsSync } from 'node:fs';
import { dirname, join, resolve, relative } from 'node:path';

// ---- s-expressions with source spans ----

function read(text) {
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
    const start = i, c = text[i];
    if (c === '(') {
      i++;
      const items = [];
      for (;;) {
        skip();
        if (i >= text.length) throw new Error(`unclosed ( at offset ${start}`);
        if (text[i] === ')') { i++; return { list: items, start, end: i }; }
        items.push(one());
      }
    }
    if (c === ')') throw new Error(`unexpected ) at offset ${i}`);
    if (c === '"') {
      let j = i + 1;
      while (j < text.length && text[j] !== '"') { if (text[j] === '\\') j++; j++; }
      i = j + 1;
      return { str: text.slice(start, i), start, end: i };
    }
    let j = i;
    while (j < text.length && !/[\s()";]/.test(text[j])) j++;
    i = j;
    return { atom: text.slice(start, j), start, end: j };
  };
  for (;;) { skip(); if (i >= text.length) return out; out.push(one()); }
}

const show = (x) => x.list ? `(${x.list.map(show).join(' ')})` : x.atom ?? x.str;
const head = (x) => x.list?.[0]?.atom;
const isAtom = (x, a) => x.atom === a;

// ---- arguments ----

const args = process.argv.slice(2);
let bare = false, outDir = null, entry = null;
for (let k = 0; k < args.length; k++) {
  if (args[k] === '--bare') bare = true;
  else if (args[k] === '-o') outDir = args[++k];
  else if (!entry) entry = args[k];
  else { console.error(`unexpected argument ${args[k]}`); process.exit(2); }
}
if (!entry) { console.error('usage: node test/bench/to-defthm.mjs [--bare] [-o DIR] FILE'); process.exit(2); }

// ---- the import closure, imported files first ----

const files = [];  // { path, text, forms }
const seen = new Set();
function load(path) {
  path = resolve(path);
  if (seen.has(path)) return;
  seen.add(path);
  const text = readFileSync(path, 'utf8');
  const forms = read(text);
  for (const f of forms) {
    if (head(f) === 'import' && f.list[1]?.str) {
      const p = join(dirname(path), JSON.parse(f.list[1].str));
      if (existsSync(p)) load(p);
    }
  }
  files.push({ path, text, forms });
}
load(entry);

const props = new Map();   // name -> { file, form, params: [names] }
const proofs = new Map();  // name -> { file, form }
for (const file of files) {
  for (const f of file.forms) {
    const name = f.list?.[1]?.atom;
    if (head(f) === 'defprop' && name) {
      props.set(name, { file, form: f, params: (f.list[2]?.list ?? []).map((p) => p.list?.[0]?.atom ?? p.atom) });
    } else if (head(f) === 'defproof' && name) proofs.set(name, { file, form: f });
  }
}

// ---- steps to hints ----

// Returns { induct, cases: [], use: [], person: [reasons] }.
function convert(name, steps) {
  const h = { induct: null, cases: [], use: [], person: [] };
  const prop = props.get(name);
  const params = new Set(prop.params);
  const cite = (x, where) => {
    if (x.atom) {
      if (x.atom === 'ih') h.person.push(`cites ih${where}`);
      return;  // a proved theorem is a rule
    }
    const n = head(x);
    if (!n) { h.person.push(`a citation ${show(x)} is not a name or an instance`); return; }
    if (n === 'ih') { h.person.push(`cites ${show(x)}${where}`); return; }
    if (where) { h.person.push(`instance ${show(x)}${where} (needs a hint on that subgoal, M3.5)`); return; }
    const p = props.get(n);
    if (!p) { h.person.push(`instance of ${n}, which is not a defprop here (an interface law or a Base fact?)`); return; }
    if (p.params.length !== x.list.length - 1) { h.person.push(`instance ${show(x)} has ${x.list.length - 1} arguments, ${n} has ${p.params.length}`); return; }
    h.use.push(`(:instance ${n} ${p.params.map((v, k) => `(${v} ${show(x.list[k + 1])})`).join(' ')})`);
  };
  // the case forms under induct or cases: only bare names map
  const subcases = (forms, what) => {
    for (const c of forms) {
      if (head(c) !== 'case') { h.person.push(`${show(c)} under ${what} is not a case`); continue; }
      let k = 2;
      if (c.list[k] && isAtom(c.list[k], ':if')) k += 2;
      const where = ` in (case ${show(c.list[1])}${k > 2 ? ` :if ${show(c.list[3])}` : ''})`;
      for (const s of c.list.slice(k)) {
        if ((head(s) === 'use' || head(s) === 'auto') && s.list.slice(1).every((x) => x.atom && x.atom !== 'ih')) continue;
        if (head(s) === 'use' || head(s) === 'auto') { for (const x of s.list.slice(1)) cite(x, where); continue; }
        h.person.push(`${head(s) ?? show(s)} step${where} (needs a hint on that subgoal, M3.5)`);
      }
    }
  };
  let ended = false;
  for (const s of steps) {
    const op = head(s) ?? s.atom;
    if (ended && op !== 'use') { h.person.push(`step ${op} after ${ended}`); continue; }
    switch (op) {
      case 'use':
        for (const x of s.list.slice(1)) cite(x, ended ? ` after ${ended}` : '');
        break;
      case 'auto':
        for (const x of s.list?.slice(1) ?? []) cite(x, '');
        ended = 'auto';
        break;
      case 'induct': {
        if (h.induct || h.cases.length) { h.person.push('a second induct or cases'); break; }
        const on = s.list[1];
        if (on && head(on) === 'case') subcases(s.list.slice(1), 'induct');
        else {
          if (on) {
            if (on.atom && !params.has(on.atom)) h.person.push(`induct on ${on.atom}, not a parameter`);
            h.induct = show(on);
          }
          subcases(s.list.slice(2), 'induct');
        }
        ended = 'induct';
        break;
      }
      case 'cases':
        if (h.induct || h.cases.length) { h.person.push('a second induct or cases'); break; }
        h.cases.push(show(s.list[1]));
        subcases(s.list.slice(2), 'cases');
        ended = 'cases';
        break;
      case 'have': h.person.push(`have ${show(s.list[1])} (state it as a lemma)`); break;
      case '?': case 'todo': h.person.push(`the proof is open (${op})`); break;
      default: h.person.push(`step ${show(s)} has no defthm form`);
    }
  }
  return h;
}

// A rule (= l r) loops when r contains an instance of l (l's variables are the
// theorem's parameters).
function loops(name) {
  const { form, params } = props.get(name);
  let body = form.list[3];
  while (head(body) === 'implies') body = body.list[2];
  if (head(body) !== '=' || !body.list[1]?.list) return false;
  const l = body.list[1], r = body.list[2], vars = new Set(params);
  const match = (p, t, s) => {
    if (p.atom && vars.has(p.atom)) {
      if (s.has(p.atom)) return show(s.get(p.atom)) === show(t);
      s.set(p.atom, t); return true;
    }
    if (p.list) return !!t.list && t.list.length === p.list.length && p.list.every((q, k) => match(q, t.list[k], s));
    return show(p) === show(t);
  };
  const occurs = (t) => match(l, t, new Map()) || (!!t.list && t.list.some(occurs));
  return occurs(r);
}

// ---- output ----

const edits = new Map();  // file -> [{ start, end, text }]
let nedit = 0;
const edit = (file, start, end, text) => { if (!edits.has(file)) edits.set(file, []); edits.get(file).push({ start, end, text, i: nedit++ }); };
const report = [];
let mech = 0, person = 0, kept = 0, total = 0;
const placed = new Map();  // theorem -> [file index, offset] where its defthm goes

for (const [name, prop] of props) {
  const pf = proofs.get(name);
  const at = pf && (files.indexOf(pf.file) > files.indexOf(prop.file) || (pf.file === prop.file && pf.form.start > prop.form.start)) ? pf : prop;
  placed.set(name, [files.indexOf(at.file), at.form.start]);
}

// (M8: no declare; the code defines the function)
const declFiles = new Set();
const top = files[files.length - 1];
const lastImport = top.forms.filter((f) => head(f) === 'import').pop();
const afterImports = lastImport ? lastImport.end : 0;
for (const file of files) {
  const declared = new Set();
  const mentions = (x) => (x.atom && declared.has(x.atom)) || (!!x.list && x.list.some(mentions));
  for (const f of file.forms) {
    if (head(f) === 'declare' && f.list[1]?.atom) { declFiles.add(file); declared.add(f.list[1].atom); edit(file, f.start, f.end, null); }
    else if (head(f) === 'defun' && file !== top && declared.size && mentions(f.list.slice(2).at(-1))) {
      declared.add(f.list[1].atom);
      edit(file, f.start, f.end, null);
      edit(top, afterImports, afterImports, `\n\n${file.text.slice(f.start, f.end)}`);
    }
  }
}

for (const [name, prop] of props) {
  total++;
  const pf = proofs.get(name);
  const h = pf ? convert(name, pf.form.list.slice(2)) : { induct: null, cases: [], use: [], person: [] };
  // a proof that follows a lemma placed after it
  if (pf) {
    const me = placed.get(name);
    const walk = (x) => {
      if (x.atom && placed.has(x.atom) && x.atom !== name) {
        const o = placed.get(x.atom);
        if (o[0] > me[0] || (o[0] === me[0] && o[1] > me[1])) h.person.push(`cites ${x.atom}, which comes later`);
      }
      x.list?.forEach(walk);
    };
    pf.form.list.slice(2).forEach(walk);
  }
  const hints = [];
  if (h.induct) hints.push(`:induct ${h.induct}`);
  if (h.cases.length) hints.push(`:cases (${h.cases.join(' ')})`);
  if (h.use.length) hints.push(`:use (${h.use.join(' ')})`);
  const { text } = prop.file;
  const f = prop.form;
  // the defprop's own text, without a :simp option (every defthm is a rule)
  let src = text.slice(f.start, f.list[3].end).replace(/^\(defprop/, '(defthm');
  let tail = '';
  // (a proof that needs a person gets no hints: its top-level steps alone are a
  // partial proof, and a partial :induct can do worse than the waterfall's own choice)
  if (hints.length && !bare && !h.person.length) tail += `\n  :hints (("Goal" ${hints.join(' ')}))`;
  if (loops(name)) tail += '\n  ; to-defthm: as a rule its right side contains its left side\n  :rule-classes nil';
  const thm = src + tail + ')';
  let block = thm;
  if (h.person.length) {
    person++;
    const reasons = [...new Set(h.person)];
    for (const r of reasons) report.push(`person ${name}: ${r}`);
    const orig = pf.file.text.slice(pf.form.start, pf.form.end).split('\n').map((l) => `; ${l}`).join('\n');
    block = `; to-defthm: needs a person: ${reasons.join('; ')}\n; the proof was:\n${orig}\n${thm}`;
  } else mech++;
  if (!pf && declFiles.has(prop.file) && prop.file !== top) {
    edit(prop.file, prop.form.start, prop.form.end, null);
    edit(top, top.text.length, top.text.length, `\n${block}\n`);
  } else if (pf && placed.get(name)[0] === files.indexOf(pf.file) && placed.get(name)[1] === pf.form.start) {
    edit(prop.file, prop.form.start, prop.form.end, null);
    edit(pf.file, pf.form.start, pf.form.end, block);
  } else {
    edit(prop.file, prop.form.start, prop.form.end, block);
    if (pf) edit(pf.file, pf.form.start, pf.form.end, null);
  }
}
for (const [name, pf] of proofs) {
  if (props.has(name)) continue;
  kept++;
  report.push(`person ${name}: no defprop (an obligation?): its defproof is kept`);
}

function apply(file) {
  // (insertions at one place keep their order: the later one is applied first)
  const es = (edits.get(file) ?? []).sort((a, b) => b.start - a.start || b.i - a.i);
  let t = file.text;
  for (const e of es) {
    if (e.text !== null) { t = t.slice(0, e.start) + e.text + t.slice(e.end); continue; }
    // a removed form takes its line and the blank line after it
    let s = e.start, end = e.end;
    while (s > 0 && t[s - 1] !== '\n' && /\s/.test(t[s - 1])) s--;
    if (t[end] === '\n') end++;
    if (t[end] === '\n' && (s === 0 || t[s - 1] === '\n')) end++;
    t = t.slice(0, s) + t.slice(end);
  }
  return t;
}

if (outDir) {
  const base = files.map((f) => dirname(f.path)).reduce((a, b) => { while (!(b + '/').startsWith(a + '/')) a = dirname(a); return a; });
  for (const file of files) {
    const p = join(outDir, relative(base, file.path));
    mkdirSync(dirname(p), { recursive: true });
    writeFileSync(p, apply(file));
  }
} else {
  const other = files.filter((f) => f !== top && edits.has(f));
  if (other.length) { console.error(`to-defthm: ${other.map((f) => relative(process.cwd(), f.path)).join(', ')} changed too: use -o DIR`); process.exit(2); }
  process.stdout.write(apply(top));
}
for (const r of report) console.error(r);
console.error(`converted ${total} theorems: ${mech} mechanically, ${person} need a person, ${kept} obligations kept`);
