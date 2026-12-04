#!/usr/bin/env node
// Feature tests for Provable Lisp (docs/language.md): node test/spec.mjs [options] [file.provable ...]
//
// Each case runs the `provable` command on a few files and matches its output.
// The command is a black box: PROVABLE (default src/provable/target/release/provable) can be any
// implementation, in any language, as long as it takes the guide's
// arguments. See test/spec/README.md for the case format.
//
//   --list        print the feature checklist ([x] passing, [ ] todo) and exit 0
//   --verbose     show the output of failing and todo cases
//   --grep TEXT   only cases whose name or feature contains TEXT
//   --jobs N      run N cases at a time (default: one per core; also JOBS=N)
//
// Exit status is 1 if a case without `todo` fails, or a `todo` case passes
// (delete its `todo` line to tick it off).

import { readFileSync, readdirSync, mkdtempSync, mkdirSync, writeFileSync, existsSync, rmSync } from 'node:fs';
import { spawn } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { dirname, join, basename } from 'node:path';
import { tmpdir, cpus } from 'node:os';

const here = dirname(fileURLToPath(import.meta.url));
const root = join(here, '..');
const specDir = join(here, 'spec');
const PROVABLE = process.env.PROVABLE ?? JSON.stringify(join(root, 'src', 'provable', 'target', 'release', 'provable'));

// ---- s-expressions (Provable Lisp output and expectation patterns) ----

export function readSexps(text) {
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

export function show(x) {
  if (Array.isArray(x)) return `(${x.map(show).join(' ')})`;
  if (typeof x === 'object') return JSON.stringify(x.str);
  return x;
}

// `_` matches any one form, `...` any run of forms (in a list); other atoms
// and strings must be equal, case-sensitively.
function match(p, v) {
  if (p === '_') return true;
  if (Array.isArray(p)) return Array.isArray(v) && matchSeq(p, 0, v, 0);
  if (typeof p === 'object') return typeof v === 'object' && !Array.isArray(v) && v.str === p.str;
  return p === v;
}
function matchSeq(ps, i, vs, j) {
  if (i === ps.length) return j === vs.length;
  if (ps[i] === '...') {
    for (let k = j; k <= vs.length; k++) if (matchSeq(ps, i + 1, vs, k)) return true;
    return false;
  }
  return j < vs.length && match(ps[i], vs[j]) && matchSeq(ps, i + 1, vs, j + 1);
}
// A pattern is found if it matches the output, or any form nested in it.
function found(p, forms) {
  const walk = (v) => match(p, v) || (Array.isArray(v) && v.some(walk));
  return forms.some(walk);
}

// ---- case files ----

function parseFile(path) {
  const lines = readFileSync(path, 'utf8').split('\n');
  const cases = [];
  let cur = null, file = null, inHeader = false;
  for (let n = 0; n < lines.length; n++) {
    const line = lines[n];
    const m = /^;;;; case (\S+)\s*$/.exec(line);
    if (m) {
      cur = { name: m[1], path, line: n + 1, feature: '', todo: null, cmd: null, checks: [], files: {} };
      cases.push(cur);
      file = null; inHeader = true;
      continue;
    }
    if (!cur) continue;
    const f = /^;;; file (\S+)\s*$/.exec(line);
    if (f) { file = f[1]; cur.files[file] = ''; inHeader = false; continue; }
    if (inHeader && line.startsWith(';;')) {
      const d = line.replace(/^;;\s?/, '');
      let dm;
      if ((dm = /^feature:\s*(.*)$/.exec(d))) cur.feature = dm[1].trim();
      else if ((dm = /^todo(?::\s*(.*))?$/.exec(d))) cur.todo = dm[1]?.trim() || 'not implemented';
      else if ((dm = /^\$\s+(.*)$/.exec(d))) cur.cmd = dm[1];
      else if ((dm = /^(expect|expect-not):\s*(.*)$/.exec(d))) {
        // a pattern may continue on the following `;;` lines until its parentheses balance
        let text = dm[2];
        while (depth(text) > 0 && n + 1 < lines.length && lines[n + 1].startsWith(';;')) text += '\n' + lines[++n].replace(/^;;/, '');
        const forms = readSexps(text);
        if (forms.length !== 1) throw new Error(`${path}:${n + 1}: ${dm[1]} needs exactly one pattern`);
        cur.checks.push({ kind: dm[1], pattern: forms[0], text: text.trim() });
      } else if ((dm = /^(output|contains|creates):\s*(.*)$/.exec(d))) cur.checks.push({ kind: dm[1], text: dm[2].trim() });
      else if (/^[a-z-]+:(\s|$)/.test(d)) throw new Error(`${path}:${n + 1}: unknown directive: ${d}`);
      // any other line is a comment
      continue;
    }
    inHeader = false;
    if (file === null) { file = 'main.provable'; cur.files[file] = ''; }
    cur.files[file] += line + '\n';
  }
  for (const c of cases) {
    if (!c.cmd) throw new Error(`${path}:${c.line}: case ${c.name} has no $ command`);
    if (!c.checks.some((k) => k.kind !== 'expect-not')) throw new Error(`${path}:${c.line}: case ${c.name} needs a positive expectation`);
    for (const k of Object.keys(c.files)) c.files[k] = c.files[k].replace(/\n+$/, '\n');
  }
  return cases;
}
function depth(text) {
  let d = 0;
  for (const c of text.replace(/"(\\.|[^"])*"/g, '')) { if (c === '(') d++; else if (c === ')') d--; }
  return d;
}

async function runCase(c) {
  const dir = mkdtempSync(join(tmpdir(), 'provable-spec-'));
  try {
    for (const [name, text] of Object.entries(c.files)) {
      mkdirSync(dirname(join(dir, name)), { recursive: true });
      writeFileSync(join(dir, name), text);
    }
    // (leading VAR=value assignments are allowed before provable)
    const cmd = c.cmd.replace(/^((?:\w+=\S*\s+)*)provable\b/, (_, env) => env + PROVABLE);
    const r = await new Promise((done) => {
      const p = spawn('sh', ['-c', cmd], { cwd: dir, stdio: ['ignore', 'pipe', 'pipe'] });
      let stdout = '', stderr = '', error = null;
      p.stdout.setEncoding('utf8').on('data', (d) => stdout += d);
      p.stderr.setEncoding('utf8').on('data', (d) => stderr += d);
      const timer = setTimeout(() => { error = 'Error: timed out after 60 s'; p.kill('SIGKILL'); }, 60000);
      p.on('error', (e) => { error = String(e); });
      p.on('close', () => { clearTimeout(timer); done({ stdout, stderr, error }); });
    });
    const stdout = r.stdout, stderr = r.stderr + (r.error ?? '');
    let forms = null, parseError = null;
    try { forms = readSexps(stdout); } catch (e) { parseError = e.message; }
    const failures = [];
    for (const k of c.checks) {
      if (k.kind === 'output') { if (stdout.trim() !== k.text) failures.push(`output is not ${k.text}`); }
      else if (k.kind === 'contains') { if (!stdout.includes(k.text)) failures.push(`output does not contain ${k.text}`); }
      else if (k.kind === 'creates') { if (!existsSync(join(dir, k.text))) failures.push(`${k.text} was not written`); }
      else if (forms === null) failures.push(`output is not s-expressions (${parseError}), so cannot match ${k.text}`);
      else if (k.kind === 'expect' && !found(k.pattern, forms)) failures.push(`no ${k.text}`);
      else if (k.kind === 'expect-not' && found(k.pattern, forms)) failures.push(`unexpected ${k.text}`);
    }
    return { ok: failures.length === 0, failures, stdout, stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

// ---- main ----

const args = process.argv.slice(2);
const list = args.includes('--list'), verbose = args.includes('--verbose');
const gi = args.indexOf('--grep');
const grep = gi >= 0 ? args[gi + 1] : null;
const files = args.filter((a, i) => !a.startsWith('--') && args[i - 1] !== '--grep' && args[i - 1] !== '--jobs');
const paths = files.length ? files : readdirSync(specDir).filter((f) => f.endsWith('.provable')).sort().map((f) => join(specDir, f));

let pass = 0, fail = 0, todo = 0, newly = 0;
const parsed = paths.map((path) => [path, parseFile(path).filter((c) => !grep || c.name.includes(grep) || c.feature.includes(grep))]);
// the cases run JOBS at a time (each in its own directory); the report is in the files' order
const ji = args.indexOf('--jobs');
const JOBS = Math.max(1, Number(ji >= 0 ? args[ji + 1] : process.env.JOBS) || cpus().length);
const queue = parsed.flatMap(([, cases]) => cases);
const results = new Map();
let next = 0;
await Promise.all(Array.from({ length: JOBS }, async () => { while (next < queue.length) { const c = queue[next++]; results.set(c, await runCase(c)); } }));
for (const [path, cases] of parsed) {
  if (!cases.length) continue;
  console.log(`\n${basename(path)}`);
  for (const c of cases) {
    const r = results.get(c);
    const label = `${c.name}${c.feature ? `  [${c.feature}]` : ''}`;
    if (list) { console.log(`  [${r.ok ? 'x' : ' '}] ${label}`); if (r.ok) pass++; else todo++; continue; }
    if (r.ok && !c.todo) { pass++; console.log(`  pass  ${label}`); continue; }
    if (!r.ok && c.todo) { todo++; console.log(`  todo  ${label}`); }
    else if (r.ok) { newly++; console.log(`  NEW   ${label}\n        passes now: delete its todo line (${basename(c.path)}:${c.line})`); }
    else { fail++; console.log(`  FAIL  ${label}  (${basename(c.path)}:${c.line})`); }
    if (!r.ok && (verbose || !c.todo)) {
      for (const f of r.failures) console.log(`        ${f}`);
      const out = (r.stdout + r.stderr).trim();
      if (out) console.log(out.split('\n').slice(0, 30).map((l) => `        | ${l}`).join('\n'));
    }
  }
}
if (list) console.log(`\n${pass} of ${pass + todo} features pass`);
else console.log(`\n${pass} passed, ${fail} failed, ${todo} todo, ${newly} newly passing`);
process.exit(!list && (fail || newly) ? 1 : 0);
