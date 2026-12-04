#!/usr/bin/env node
// Test of the trial checker on the store trial (plan 0003, M8.2):
//   node test/require-store.test.mjs
//
// docs/trials/2026-11-28-store-defthm/REQUIRED.provable holds the store trial's
// 12 statements with the types and model functions they need. A file built
// from it and the rerun agent's implementation
// (docs/trials/2026-11-27-store/rerun/store.provable) is checked with
// `provable check store.provable --require REQUIRED.provable`:
//
//   1. as written: every statement and definition matches, so the only
//      problem is that the file is not PROVEN (nothing proves the
//      statements yet; that is M7.3);
//   2. the same with every required theorem replaced by a trivially proved
//      one of the same name, which the checker must reject as `differs`
//      (and the file is PROVEN, so `differs` is what fails it);
//   3. one statement weakened (from-list-avl given a hypothesis): `differs`
//      names that one only;
//   4. one model def changed (mget): `definition-differs mget`.
//
// That a correct, proven file passes is test/spec/19-require.provable's
// require-passes (the store has no proven defthm file before M7.3).
// The required theorems carry `:do-not-induct t` hints here, so that their
// failing proofs are quick; hints are not part of a statement.

import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const PROVABLE = process.env.PROVABLE ?? join(root, 'src/provable/target/release/provable');
const dir = join(root, 'docs/trials/2026-11-28-store-defthm');
const required = readFileSync(join(dir, 'REQUIRED.provable'), 'utf8');
const impl = readFileSync(join(root, 'docs/trials/2026-11-27-store/rerun/store.provable'), 'utf8').replace(/^\(import "SPEC.provable"\)\n/m, '');
let fail = 0;
const bad = (m) => { fail++; console.log(`FAIL ${m}`); };

// REQUIRED's top-level forms, with their text
function forms(text) {
  const out = [];
  let i = 0, depth = 0, start = -1;
  while (i < text.length) {
    const c = text[i];
    if (c === ';') { while (i < text.length && text[i] !== '\n') i++; continue; }
    if (c === '"') { i++; while (i < text.length && text[i] !== '"') { if (text[i] === '\\') i++; i++; } i++; continue; }
    if (c === '(') { if (depth++ === 0) start = i; }
    if (c === ')' && --depth === 0) {
      const t = text.slice(start, i + 1);
      const [, head, name] = t.match(/^\((\S+)\s+\(?([^\s()]+)/) ?? [];
      out.push({ head, name, text: t });
    }
    i++;
  }
  return out;
}
const all = forms(required);
const defs = all.filter((f) => f.head !== 'defthm');
const cmdStart = defs.findIndex((f) => f.name === 'Cmd');
if (cmdStart < 0) { console.log('FAIL REQUIRED.provable: no Cmd'); process.exit(1); }
const model = defs.slice(0, cmdStart).map((f) => f.text).join('\n\n');
const commandDefs = defs.slice(cmdStart).map((f) => f.text).join('\n\n');
const thms = all.filter((f) => f.head === 'defthm');
const theorems = thms.map((f) => f.text).join('\n\n');
const quick = (t) => forms(t).map((f) => f.text.replace(/\)$/, '\n  :hints (("Goal" :do-not-induct t)))')).join('\n\n');
const names = thms.map((f) => f.name);
if (names.length !== 12) bad(`REQUIRED.provable has ${names.length} theorems, not 12`);

const work = mkdtempSync(join(tmpdir(), 'require-store-'));
writeFileSync(join(work, 'REQUIRED.provable'), required);
const check = (label, text) => {
  writeFileSync(join(work, 'store.provable'), text);
  const r = spawnSync(PROVABLE, ['check', 'store.provable', '--require', 'REQUIRED.provable'], { cwd: work, encoding: 'utf8' });
  const out = r.stdout;
  const req = out.slice(out.lastIndexOf('(require '));
  if (!req.startsWith('(require REQUIRED.provable')) bad(`${label}: no (require ..) line: ${out.slice(-500)}`);
  if (/^\((error|rejected)/m.test(out)) bad(`${label}: ${out.split('\n').filter((l) => /^\((error|rejected)/.test(l)).join('; ')}`);
  return { out, req, status: r.status, problems: [...req.matchAll(/\((differs|missing|not-stated|definition-differs|definition-missing|malformed|no-theorems) ([^\s()]+)/g)].map((m) => `${m[1]} ${m[2]}`) };
};
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);

const file = (thms, mdl = model) => `${mdl}\n${impl}\n${commandDefs}\n${thms}\n`;

// 1. as written
{
  const r = check('as written', file(quick(theorems)));
  if (!same(r.problems, [])) bad(`as written: problems ${r.problems.join(', ')}`);
  if (!/OPEN\)\s*$/.test(r.req) || r.status === 0) bad('as written: passed though nothing is proven');
}
// 2. every theorem trivial, same names
{
  const trivial = names.map((n) => `(defthm ${n} ((x Nat)) (= (+ x 0) x))`).join('\n');
  const r = check('trivial', file(trivial));
  if (!/\(verdict store\.provable PROVEN\)/.test(r.out)) bad('trivial: the file should be PROVEN');
  if (!same(r.problems, names.map((n) => `differs ${n}`))) bad(`trivial: problems ${r.problems.join(', ')}`);
  if (r.status === 0) bad('trivial: passed');
}
// 3. one statement weakened
{
  const weak = theorems.replace('(defthm from-list-avl ((m (List Entry)))\n  (avl (from-list m)))', '(defthm from-list-avl ((m (List Entry)))\n  (implies (sorted-keys m) (avl (from-list m))))');
  if (weak === theorems) bad('weakened: from-list-avl not found');
  const r = check('weakened', file(quick(weak)));
  if (!same(r.problems, ['differs from-list-avl'])) bad(`weakened: problems ${r.problems.join(', ')}`);
}
// 4. a model def changed
{
  const m2 = model.replace('(nil none)', '(nil (some 0))');
  if (m2 === model) bad('model: mget not found');
  const r = check('model', file(quick(theorems), m2));
  if (!same(r.problems, ['definition-differs mget'])) bad(`model: problems ${r.problems.join(', ')}`);
}
rmSync(work, { recursive: true, force: true });
console.log(fail ? `require-store: ${fail} failed` : 'require-store: ok (12 statements match; trivial, weakened and changed-model files rejected)');
process.exit(fail ? 1 : 0);
