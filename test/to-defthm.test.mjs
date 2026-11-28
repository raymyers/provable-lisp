#!/usr/bin/env node
// Test of bench/to-defthm.mjs (plan task P1): node test/to-defthm.test.mjs
//
// Converts agent A's IsaPlanner proof (bench/isaplanner/agents/A/PROOF.canon,
// with its SPEC.canon) with and without --bare, and checks both outputs with
// canon (CANON, default rust/target/release/canon): no error, no defprop or
// defproof left, the expected split between mechanical and needs-a-person,
// and at least MIN proven (18 of 22 on 2026-11-28: rev-drop and rev-take need
// their case-level hints, and p72 and p74 cite them).

import { spawn, spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const CANON = process.env.CANON ?? join(root, 'rust/target/release/canon');
const MIN = 18;
const src = join(root, 'bench/isaplanner/agents/A/PROOF.canon');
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
  const conv = spawnSync(process.execPath, [join(root, 'bench/to-defthm.mjs'), ...(flag ? [flag] : []), '-o', dir, src], { encoding: 'utf8' });
  const label = flag ?? 'with hints';
  if (conv.status !== 0) { bad(`${label}: to-defthm exited ${conv.status}: ${conv.stderr}`); return; }
  if (!/converted 22 theorems: 17 mechanically, 5 need a person, 0 obligations kept/.test(conv.stderr)) bad(`${label}: counts: ${conv.stderr.trim().split('\n').pop()}`);
  const text = readFileSync(join(dir, 'PROOF.canon'), 'utf8') + readFileSync(join(dir, 'SPEC.canon'), 'utf8');
  if (/^\((defprop|defproof) /m.test(text)) bad(`${label}: a defprop or defproof is left`);
  if (!flag && !/:hints \(\("Goal" :induct \(drop i xs\)\)\)/.test(text)) bad(`${label}: no :induct hint for len-drop`);
  if (flag && /:hints/.test(text)) bad(`${label}: --bare left a :hints`);
  const out = await run(CANON, ['check', 'PROOF.canon'], dir);
  const errors = out.split('\n').filter((l) => /^\((error|rejected)/.test(l));
  if (errors.length) bad(`${label}: ${errors.join('; ')}`);
  const proven = (out.match(/^\s*\(proven /gm) ?? []).length;
  if (proven < MIN) bad(`${label}: ${proven} proven, expected at least ${MIN}`);
  return `${label}: ${proven} of 22 proven`;
}));
rmSync(work, { recursive: true, force: true });
console.log(results.filter(Boolean).join('; '));
console.log(fail ? `to-defthm: ${fail} failed` : 'to-defthm: ok');
process.exit(fail ? 1 : 0);
