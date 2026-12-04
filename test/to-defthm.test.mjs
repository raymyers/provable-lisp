#!/usr/bin/env node
// Test of test/bench/to-defthm.mjs (plan task P1): node test/to-defthm.test.mjs
//
// Converts agent A's IsaPlanner proof (test/bench/isaplanner/agents/A/PROOF.provable,
// with its SPEC.provable) with and without --bare, and checks both outputs with
// provable (PROVABLE, default src/provable/target/release/provable): no error, no defprop or
// defproof left, the expected split between mechanical and needs-a-person,
// and at least MIN proven (18 of 22 on 2026-11-28: rev-drop and rev-take
// needed their case-level hints, and p72 and p74 cite them; 22 of 22 since R2,
// backchaining). Then a small project with
// a `declare` (gone since M8): the declare goes, a def calling the declared
// function and a defprop with no proof move after the code, and it checks.

import { spawn, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const PROVABLE = process.env.PROVABLE ?? join(root, 'src/provable/target/release/provable');
const MIN = 22;
const src = join(root, 'test/bench/isaplanner/agents/A/PROOF.provable');
const work = mkdtempSync(join(tmpdir(), 'to-defthm-'));
let fail = 0;
const bad = (m) => { fail++; console.log(`FAIL ${m}`); };

const run = (cmd, args, cwd) => new Promise((ok) => {
  const p = spawn(cmd, args, { cwd });
  let out = '';
  p.stdout.on('data', (d) => { out += d; });
  p.stderr.on('data', (d) => { out += d; });
  p.on('close', () => ok(out));
});

const results = await Promise.all(['--bare', null].map(async (flag) => {
  const dir = join(work, flag ? 'bare' : 'hints');
  const conv = spawnSync(process.execPath, [join(root, 'test/bench/to-defthm.mjs'), ...(flag ? [flag] : []), '-o', dir, src], { encoding: 'utf8' });
  const label = flag ?? 'with hints';
  if (conv.status !== 0) { bad(`${label}: to-defthm exited ${conv.status}: ${conv.stderr}`); return; }
  if (!/converted 22 theorems: 17 mechanically, 5 need a person, 0 obligations kept/.test(conv.stderr)) bad(`${label}: counts: ${conv.stderr.trim().split('\n').pop()}`);
  const text = readFileSync(join(dir, 'PROOF.provable'), 'utf8') + readFileSync(join(dir, 'SPEC.provable'), 'utf8');
  if (/^\((defprop|defproof) /m.test(text)) bad(`${label}: a defprop or defproof is left`);
  if (!flag && !/:hints \(\("Goal" :induct \(drop i xs\)\)\)/.test(text)) bad(`${label}: no :induct hint for len-drop`);
  if (flag && /:hints/.test(text)) bad(`${label}: --bare left a :hints`);
  const out = await run(PROVABLE, ['check', 'PROOF.provable'], dir);
  const errors = out.split('\n').filter((l) => /^\((error|rejected)/.test(l));
  if (errors.length) bad(`${label}: ${errors.join('; ')}`);
  const proven = (out.match(/^\s*\(proven /gm) ?? []).length;
  if (proven < MIN) bad(`${label}: ${proven} proven, expected at least ${MIN}`);
  return `${label}: ${proven} of 22 proven`;
}));
{
  const d = join(work, 'declare'), o = join(work, 'declare-out');
  mkdirSync(d);
  writeFileSync(join(d, 'SPEC.provable'), [
    '(declare double ((x Nat)) Nat)',
    '(defun quad ((x Nat)) Nat (double (double x)))',
    '(defun inc ((x Nat)) Nat (+ x 1))',
    '(defprop double-def ((x Nat)) (= (double x) (+ x x)))',
    '(defprop quad-def ((x Nat)) (= (quad x) (* 4 x)))', ''].join('\n'));
  writeFileSync(join(d, 'code.provable'), '(import "SPEC.provable")\n(defun double ((x Nat)) Nat (* 2 x))\n');
  writeFileSync(join(d, 'PROOF.provable'), '(import "SPEC.provable")\n(import "code.provable")\n(defproof quad-def)\n');
  const conv = spawnSync(process.execPath, [join(root, 'test/bench/to-defthm.mjs'), '-o', o, join(d, 'PROOF.provable')], { encoding: 'utf8' });
  if (conv.status !== 0) bad(`declare: to-defthm exited ${conv.status}: ${conv.stderr}`);
  const text = ['SPEC.provable', 'code.provable', 'PROOF.provable'].map((f) => readFileSync(join(o, f), 'utf8')).join('');
  if (/\(declare /.test(text)) bad('declare: a declare is left');
  const out = await run(PROVABLE, ['check', 'PROOF.provable'], o);
  if (!/\(proven double-def/.test(out) || !/\(proven quad-def/.test(out) || !/PROVEN\)\s*$/.test(out)) bad(`declare: ${out.trim()}`);
  else results.push('declare: moved and proven');
}
rmSync(work, { recursive: true, force: true });
console.log(results.filter(Boolean).join('; '));
console.log(fail ? `to-defthm: ${fail} failed` : 'to-defthm: ok');
process.exit(fail ? 1 : 0);
