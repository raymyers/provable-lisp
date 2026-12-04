#!/usr/bin/env node
// Builds the suggestion benchmark's corpus (test/bench/suggest/README.md): failing
// theorems with a known missing lemma, made from files that prove by
// deleting a helper lemma one of their theorems needs.
//
//   node test/bench/suggest/make.mjs          writes test/bench/suggest/cases/*.provable and cases.tsv
//
// For each defthm L of a source file, and each later defthm T in order: the
// file up to T without L. When T is not proven there, the other theorems
// that L's absence breaks are dropped too (they depended on L), so that T
// is the only open theorem; the case is kept when T proves again with L put
// back where it was, with mm0-c's verdict. At most PER_LEMMA cases a lemma:
// the first theorems that need it. Theorems the source does not prove are
// left out. The corpus is committed: run this again only to add sources.

import { readFileSync, writeFileSync, mkdirSync, rmSync, mkdtempSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { dirname, join, relative, resolve, basename } from 'node:path';
import { fileURLToPath } from 'node:url';
import { tmpdir } from 'node:os';
import { readAll } from '../../../apps/web/forms.js';

const here = dirname(fileURLToPath(import.meta.url));
const root = resolve(here, '../../..');
const PROVABLE = process.env.PROVABLE ?? join(root, 'src/provable/target/release/provable');
const SOURCES = [
  'test/bench/suggest/textbook/mynat.provable',
  'test/bench/suggest/textbook/lists.provable',
  'test/bench/suggest/textbook/tm.provable',
  'test/bench/suggest/textbook/tm-result.provable',
  'apps/web/examples/rle.provable',
  'apps/web/examples/sort.provable',
  'apps/web/examples/merge.provable',
  'test/bench/isaplanner/lemmas/A.provable',
  'test/bench/isaplanner/lemmas/B.provable',
  'test/bench/store/types.provable',
  'test/bench/suggest/ports/run-length-encoding-proves.provable',
  'test/bench/suggest/ports/merge-with-measure-proves.provable',
];
const casesDir = join(here, 'cases');
// How many cases a lemma gives: the first theorems, in order, that need it.
const PER_LEMMA = 2;

const atom = (x) => (x?.kind === 'atom' ? x.text : null);

/** `provable check FILE --verdict` on a text: {statuses: Map name -> status, verdict}. */
export function check(text, dir, extra = []) {
  const tmp = mkdtempSync(join(tmpdir(), 'provable-sg-'));
  const f = join(dir, `.make-${basename(tmp)}.provable`);
  writeFileSync(f, text);
  const r = spawnSync(PROVABLE, ['check', basename(f), '--verdict', ...extra], { cwd: dir, encoding: 'utf8', timeout: 300_000 });
  rmSync(f, { force: true }); rmSync(tmp, { recursive: true, force: true });
  const out = r.stdout ?? '';
  const statuses = new Map();
  for (const m of out.matchAll(/\((proven|open|false|blocked|error|vacuous-risk) ([^\s()]+)/g)) if (!statuses.has(m[2])) statuses.set(m[2], m[1]);
  return { out, statuses, verdict: /\(verdict \S+ PROVEN\)/.test(out) };
}

function forms(text) {
  return readAll(text).map((x) => ({ x, src: text.slice(x.start, x.end), head: atom(x.items?.[0]), name: atom(x.items?.[1]) }));
}

function main() {
  rmSync(casesDir, { recursive: true, force: true });
  mkdirSync(casesDir, { recursive: true });
  const rows = [];
  for (const rel of SOURCES) {
    const path = join(root, rel);
    const dir = dirname(path);
    const text = readFileSync(path, 'utf8');
    const fs = forms(text);
    // (the theorems the file does not prove are left out: a case is about one failure)
    const orig = check(text, dir).statuses;
    const thms = fs.map((f, i) => [f, i]).filter(([f]) => f.head === 'defthm' && orig.get(f.name) === 'proven');
    const unproven = new Set(fs.map((f, i) => [f, i]).filter(([f]) => f.head === 'defthm' && orig.get(f.name) !== 'proven').map(([, i]) => i));
    for (const [L, li] of thms) {
      if (/:rule-classes\s+nil/.test(L.src)) continue;
      let found = 0;
      for (const [T, ti] of thms.filter(([, i]) => i > li)) {
        let keep = fs.slice(0, ti + 1).map((f, i) => [f, i]).filter(([, i]) => i !== li && !unproven.has(i));
        const build = (ks) => ks.map(([f]) => f.src).join('\n') + '\n';
        let r = check(build(keep), dir);
        if (r.statuses.get(T.name) === 'proven' || r.statuses.get(T.name) === 'false') continue;
        // (drop the other theorems that needed L)
        for (let k = 0; k < 3; k++) {
          const bad = keep.filter(([f]) => f.head === 'defthm' && f.name !== T.name && r.statuses.get(f.name) !== 'proven');
          if (!bad.length) break;
          keep = keep.filter((p) => !bad.includes(p));
          r = check(build(keep), dir);
        }
        if (r.statuses.get(T.name) === 'proven') continue;
        const others = keep.filter(([f]) => f.head === 'defthm' && f.name !== T.name);
        if (others.some(([f]) => r.statuses.get(f.name) !== 'proven')) break;
        // (L back where it was: before an in-theory that follows it, as decode-push)
        const withL = [...keep.filter(([, i]) => i < li), [L, li], ...keep.filter(([, i]) => i > li)];
        const r2 = check(build(withL), dir);
        if (r2.statuses.get(T.name) !== 'proven' || !r2.verdict) break;
        const src = basename(rel, '.provable');
        const id = `${src}--${T.name}--${L.name}`;
        // (imports by path relative to the case's directory)
        const body = build(keep).replace(/\(import "([^"]+)"\)/g, (_, p) => `(import "${relative(casesDir, resolve(dir, p))}")`);
        writeFileSync(join(casesDir, `${id}.provable`), `; ${rel} up to ${T.name}, without ${L.name} (test/bench/suggest/make.mjs)\n${body}`);
        const stmt = L.x.items[3] ? text.slice(L.x.items[3].start, L.x.items[3].end).replace(/\s+/g, ' ') : '';
        rows.push([id, T.name, L.name, rel, stmt, L.src.replace(/\s+/g, ' ')]);
        console.error(`case ${id}`);
        if (++found >= PER_LEMMA) break;
      }
    }
  }
  writeFileSync(join(here, 'cases.tsv'), ['case\ttheorem\tlemma\tsource\tstatement\tdefthm', ...rows.map((r) => r.join('\t'))].join('\n') + '\n');
  console.error(`${rows.length} cases`);
}

if (import.meta.url === `file://${process.argv[1]}`) main();
