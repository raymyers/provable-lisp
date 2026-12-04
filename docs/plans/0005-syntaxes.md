# Syntaxes: `sexpr` and `pythonic`

Goal: a file is written in either syntax, as its `#lang` line says, and
converts to the other and back without loss (`docs/adr/0010-syntaxes.md`).
The editor shows a file either way on demand.

The contract is `test/syntax/` and `test/syntax.test.mjs`. The design
prototype is `docs/notes/debug-scripts/syntax-prototype.mjs` (JS; both
readers and printers). It passes the test
(`SYNTAX_PROTOTYPE=1 node test/syntax.test.mjs`) and wrote the pythonic
halves of the pairs, so the Rust port has a reference to compare with,
line by line.

## 0. Decide and pin (done)

- [x] ADR 0010, status proposed
- [x] The user's changes (2026-12-03): Python's `if`/`elif`/`else`; `|` for
      `type` and `match` only; `fun`, `thm`, `type`, `const` and the other
      defining forms without `def`
- [x] The prototype, run over the corpus: 699 chunks round-trip
- [x] `test/syntax/all.{sexpr,pythonic}.lisp`: every form, PROVEN
- [x] `test/syntax/shapes.{sexpr,pythonic}.lisp`: lists outside the sugar,
      comments in every kind of place
- [x] `test/syntax.test.mjs` in the gate, `todo` until `canon convert` exists
- [ ] The user accepts the ADR (the row spellings, the reserved characters)

## 1. The document and `canon convert`

- [ ] `src/canon/src/syntax/`: the document (forms, comments, blank lines)
      beside `Sexp`; the sexpr reader fills it. `read` and `read_spans` keep
      their signatures, so nothing downstream changes
- [ ] `#lang` arguments: `:syntax sexpr|pythonic`, E001 for another keyword
      or value; `test/spec/28-lang.canon` gets the cases
- [ ] Reserved characters in symbols (`, [ ] { } | #`, a final `:`): E001,
      with a spec case
- [ ] The sexpr printer (canonical layout), then the pythonic printer and
      reader, ported from the prototype: the plain layer first, then the
      table of rows as one table that the reader and the printer both use
- [ ] `canon convert FILE --to SYNTAX`; `node test/syntax.test.mjs` passes
      without `SYNTAX_PROTOTYPE` (the `todo` line goes by itself)
- [ ] Unit tests: random trees with random comments, `read(print(d)) = d` in
      both syntaxes

## 2. Checking a pythonic file

- [ ] `read_spans` for pythonic: positions of every form, so an error's
      `:at` is right in a pythonic file (spec cases: a type error, an
      unknown name, a reader error, each in both syntaxes with its position)
- [ ] `canon check`, `run`, `ask`, `audit`, `advise`, `extract` on a
      pythonic file; a sexpr file importing a pythonic one, and the reverse
- [ ] The test's step 2 (the same gate for `all` in both) passes
- [ ] Reader errors in pythonic say what is wrong in pythonic terms
      (`expected |`, `+ and - together need parentheses`), with E001

## 3. The editor

- [ ] wasm: `canon_convert(text, to)`
- [ ] A toggle in the page that converts the buffer; the text of the other
      view is kept and put back when this view was not edited
- [ ] `apps/web/forms.js`: the split into top-level forms for pythonic (a
      form starts at column 0), so marks, incremental checks and
      `lineTargets` work; `test/feedback-sweep.mjs` runs over the pythonic
      conversion of the spec cases too
- [ ] The language server: `library.rs`'s outline for pythonic, and a
      `convert` code action
- [ ] Suggestion buttons insert their edit in the buffer's syntax

## 4. Output and docs

- [ ] The panel shows the terms of checkpoints and suggestions in the
      buffer's syntax (a printer call; the protocol stays sexpr)
- [ ] `docs/language.md`: a section on syntaxes, with the table of rows;
      `canon guide syntax`
- [ ] Highlighting: a CodeMirror mode and a tree-sitter grammar for
      pythonic (the Zed extension picks by the `#lang` line)
- [ ] ADR 0010 to accepted, with what changed on the way

## Later, each on its own

- Rows for hints (a goal's hints as a block)
- A reading for `'x`
- `--syntax` for the terms in `canon check`'s own output
