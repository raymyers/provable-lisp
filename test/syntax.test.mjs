#!/usr/bin/env node
// The two syntaxes (docs/adr/0010-syntaxes.md): node test/syntax.test.mjs
//
// A file is written in `sexpr` or in `pythonic`, as its #lang line says, and
// `provable convert FILE --to SYNTAX` prints it in the other, or in its own
// (the canonical layout). The conversion is one-to-one, so this test holds
// both directions to the text:
//
//   1. the pairs test/syntax/NAME.sexpr.provable and NAME.pythonic.provable, one file
//      in the two syntaxes: each converts to the other as written, and to
//      itself. `all` has every form of the language; `shapes` has the lists
//      outside the sugar, and comments in every kind of place.
//   2. `all` checks the same in both: the same gate, PROVEN.
//   3. the corpus (every case of test/spec, Base, the editor's examples, the
//      benchmarks): sexpr -> pythonic -> sexpr gives the canonical sexpr, and
//      the pythonic text is a fixed point; no comment is lost on the way.
//
//   4. pythonic takes a space before a call's parenthesis (`f (a)`), which
//      the canonical layout never writes: the corpus with one before every
//      call reads to the same sexpr.

import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, readdirSync, rmSync, statSync, writeFileSync, copyFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const PROVABLE = process.env.PROVABLE ?? join(root, 'src/provable/target/release/provable');
const dir = join(root, 'test/syntax');
const PAIRS = ['all', 'shapes'];
const SYNTAXES = ['sexpr', 'pythonic'];
// the corpus must mostly convert: a converter that reads nothing passes nothing
const MIN_CHUNKS = 600;
const work = mkdtempSync(join(tmpdir(), 'syntax-'));
let fail = 0;
const bad = (m) => { fail++; if (fail <= 20) console.log(`FAIL ${m}`); };
const provable = (args, cwd) => spawnSync(PROVABLE, args, { cwd, encoding: 'utf8', maxBuffer: 1 << 26 });

// ---- the converter
let k = 0;
const convert = (text, to) => {
  const f = join(work, `c${k++}.provable`);
  writeFileSync(f, text);
  const r = provable(['convert', f, '--to', to]);
  return r.status === 0 ? r.stdout : null;
};

const read = (name, syntax) => readFileSync(join(dir, `${name}.${syntax}.provable`), 'utf8');
const gate = (name, syntax) => {
  for (const f of ['lib.provable', `${name}.${syntax}.provable`]) copyFileSync(join(dir, f), join(work, f === 'lib.provable' ? f : 'main.provable'));
  return provable(['check', 'main.provable'], work).stdout;
};

// ---- 0. the pairs as written
for (const name of PAIRS) for (const s of SYNTAXES) {
  const text = read(name, s);
  const want = s === 'pythonic' ? '#lang provable-lisp :syntax pythonic\n' : '#lang provable-lisp\n';
  if (!text.startsWith(want)) bad(`${name}.${s}.provable does not start with ${want.trim()}`);
  for (const [k, line] of text.split('\n').entries()) if (line.length > 78) bad(`${name}.${s}.provable:${k + 1} is over 78 columns`);
}
const sexprGate = gate('all', 'sexpr');
if (!/\bPROVEN\)\s*$/.test(sexprGate)) bad(`all.sexpr.provable is not PROVEN:\n${sexprGate}`);

// ---- 1. the pairs, both directions and each to itself
const diff = (got, want) => {
  if (got === null) return 'did not convert';
  const a = got.split('\n'), b = want.split('\n');
  const k = a.findIndex((l, j) => l !== b[j]);
  return `line ${k + 1}:\n    got  ${a[k]}\n    want ${b[k]}`;
};
for (const name of PAIRS) for (const from of SYNTAXES) for (const to of SYNTAXES) {
  const got = convert(read(name, from), to), want = read(name, to);
  if (got !== want) bad(`${name}.${from}.provable --to ${to} is not ${name}.${to}.provable, ${diff(got, want)}`);
}

// ---- 2. the same gate in both syntaxes
{
  const pythonicGate = gate('all', 'pythonic');
  if (pythonicGate !== sexprGate) bad(`all.pythonic.provable does not check as all.sexpr.provable does:\n${pythonicGate}`);
}

// ---- 3. the corpus
// (not the dot files: other tests of the gate write theirs while this runs, and remove them)
const walk = (d) => readdirSync(d).filter((n) => !n.startsWith('.')).flatMap((n) => {
  const p = join(d, n);
  return statSync(p).isDirectory() ? walk(p) : /\.provable$/.test(n) ? [p] : [];
});
const files = [...walk(join(root, 'test/spec')), join(root, 'src/lib/base.provable'), ...walk(join(root, 'apps/web/examples')), ...walk(join(root, 'test/bench'))];
// (a spec file holds many cases, some unreadable on purpose: each is a chunk)
const chunks = (src) => (/^;;;; case /m.test(src) ? src.split(/^(?=;;;; case |;;; file )/m) : [src]);
const comments = (text, leader) => text.split('\n').filter((l) => new RegExp(`^[^"]*${leader}`).test(l) && !l.startsWith('#lang')).length;
// a pythonic text with a space before the `(` of every call of a name (not
// of an operator or a keyword, where parentheses group, nor on an impl's
// line, whose two heads stand side by side)
const OPS = new Set(['->', '??', 'or', 'and', '=', '<', '<=', '>', '>=', '+', '-', '*', '/', '%']);
function spaced(text) {
  return text.split('\n').map((line) => {
    if (/^\s*impl\b/.test(line) || line.startsWith('#lang')) return line;
    let out = '', tok = '';
    for (let i = 0; i < line.length; i++) {
      const c = line[i];
      if (c === '#') return out + line.slice(i);
      if (c === '"') {
        let j = i + 1;
        while (j < line.length && line[j] !== '"') j += line[j] === '\\' ? 2 : 1;
        out += line.slice(i, j + 1); i = j; tok = '';
        continue;
      }
      if (c === '(' && tok && !tok.startsWith(':') && !OPS.has(tok)) out += ' ';
      tok = /[\s()\[\],|]/.test(c) ? '' : tok + c;
      out += c;
    }
    return out;
  }).join('\n');
}
let converted = 0;
for (const file of files) for (const chunk of chunks(readFileSync(file, 'utf8'))) {
  const sexpr = convert(chunk, 'sexpr');
  if (sexpr === null) continue; // not readable (an error case, another language)
  converted++;
  const where = `${file.slice(root.length + 1)}: ${chunk.split('\n')[0].slice(0, 50)}`;
  const pythonic = convert(sexpr, 'pythonic');
  if (pythonic === null) { bad(`${where}: no pythonic`); continue; }
  if (convert(pythonic, 'sexpr') !== sexpr) bad(`${where}: sexpr -> pythonic -> sexpr is not the sexpr`);
  if (convert(pythonic, 'pythonic') !== pythonic) bad(`${where}: the pythonic text is not a fixed point`);
  if (convert(sexpr, 'sexpr') !== sexpr) bad(`${where}: the sexpr text is not a fixed point`);
  if (convert(spaced(pythonic), 'sexpr') !== sexpr) bad(`${where}: with a space before each call's parenthesis it reads otherwise`);
  if (comments(pythonic, '#') !== comments(sexpr, ';')) bad(`${where}: ${comments(sexpr, ';')} comment lines became ${comments(pythonic, '#')}`);
}
// the editor's pythonic example is its sexpr example, converted
{
  const ex = (n) => readFileSync(join(root, 'apps/web/examples', n), 'utf8');
  if (convert(ex('rev.provable'), 'pythonic') !== ex('rev.pythonic.provable')) bad('apps/web/examples/rev.pythonic.provable is not rev.provable in pythonic (provable convert apps/web/examples/rev.provable --to pythonic)');
}
if (converted < MIN_CHUNKS) bad(`only ${converted} chunks of the corpus converted (at least ${MIN_CHUNKS} do)`);

rmSync(work, { recursive: true, force: true });
console.log(fail ? `syntax: ${fail} failed` : `syntax: ${PAIRS.length} pairs convert both ways, ${converted} corpus chunks round-trip`);
process.exit(fail ? 1 : 0);
