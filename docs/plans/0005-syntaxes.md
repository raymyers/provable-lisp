# Syntaxes: `sexpr` and `pythonic`

> Names: this plan was written when the tool was `canon` and its files `.lisp`
> (and `.canon` before). Since plan 0006 they are `provable` and `.provable`:
> read `canon convert NAME.sexpr.lisp` as `provable convert NAME.sexpr.provable`,
> `src/canon/` as `src/provable/`, `rev.lisp` as `rev.provable`.

Goal: a file is written in either syntax, as its `#lang` line says, and
converts to the other and back without loss (`docs/adr/0010-syntaxes.md`).
The editor shows a file either way on demand.

The contract is `test/syntax/` and `test/syntax.test.mjs`. The design
prototype (a JS script) wrote the first pythonic halves of the pairs and
was the reference for the port; canon's `src/canon/src/doc.rs` replaced it
(they agreed on every chunk of the corpus), and it is removed. The pythonic
half of a pair is now `canon convert NAME.sexpr.lisp --to pythonic`.

## 0. Decide and pin (done)

- [x] ADR 0010, status proposed
- [x] The user's changes (2026-12-03): Python's `if`/`elif`/`else`; `|` for
      `type` and `match` only; `fun`, `thm`, `type`, `const` and the other
      defining forms without `def`
- [x] The prototype, run over the corpus: 699 chunks round-trip
- [x] `test/syntax/all.{sexpr,pythonic}.provable`: every form, PROVEN
- [x] `test/syntax/shapes.{sexpr,pythonic}.provable`: lists outside the sugar,
      comments in every kind of place
- [x] `test/syntax.test.mjs` in the gate, `todo` until `canon convert` exists
- [x] The user's change (2026-12-03): names have `_` in pythonic where
      sexpr has `-`
- [x] The user's changes (2026-12-03): an expression goes on over lines
      indented more; a form may start after a colon; an operator's
      character ends a name, and backticks hold a name as sexpr writes it
- [x] The user's change (2026-12-04): a let at the end of a block is its
      binding lines and then its body, without `let` and its block
- [x] The user accepts the ADR (2026-12-03), with `const n: T := v` and a
      space allowed before a call's parenthesis

## 1. The document and `canon convert`

- [x] `src/canon/src/doc.rs`: the document (forms, comments, blank lines)
      beside `Sexp`, with a reader and a printer for each syntax. `read` and
      `read_spans` keep their signatures, so nothing downstream changes
- [x] `#lang` arguments: `:syntax sexpr|pythonic`, E001 for another keyword
      or value; `test/spec/28-lang.canon` has the cases
- [x] Reserved characters in symbols (`, [ ] { } | #`, a final `:`): E001,
      with a spec case
- [x] The sexpr printer (canonical layout), the pythonic printer and
      reader, ported from the prototype. (The rows are still two tables,
      `row` for the printer and `row_p` for the reader: one table is left)
- [x] `canon convert FILE --to SYNTAX`; `node test/syntax.test.mjs` passes
- [ ] One table of rows for the reader and the printer
- [ ] Unit tests: random trees with random comments, `read(print(d)) = d` in
      both syntaxes

## 2. Checking a pythonic file

- [x] `read_spans` for pythonic: positions of every form, so an error's
      `:at` is right in a pythonic file (spec cases: an unknown name and a
      reader error, with their positions)
- [x] `canon check` on a pythonic file; a sexpr file importing a pythonic
      one, and the reverse (spec cases)
- [ ] `run`, `ask`, `audit`, `advise`, `extract` on a pythonic file: they
      read through the same reader, but no test runs them yet
- [x] The test's step 2 (the same gate for `all` in both) passes
- [x] Reader errors in pythonic say what is wrong in pythonic terms
      (`+ and - together need parentheses`), with E001
- [x] A pythonic file with a reading error: the editor's check keeps the
      forms above the form that does not read

## 3. The editor

- [x] wasm: `canon_convert(text, to)`
- [x] The header's S-expr / Pythonic buttons convert the buffer; the text of the other view is
      kept and put back when this view was not edited
- [x] A pythonic example in the editor (`examples/rev.pythonic.lisp`, kept
      equal to the conversion of `rev.lisp` by the syntax test), and
      highlighting for pythonic in the page
- [x] `apps/web/forms.js`: the split into top-level forms for pythonic (a
      form starts at column 0), so marks and incremental checks work
      (`apps/web/syntax-test.mjs`, in the browser tests)
- [ ] `test/feedback-sweep.mjs` over the pythonic conversion of the spec
      cases too
- [ ] In a pythonic buffer: the console's "run the expression at the
      cursor", go to definition, hover and completion (they read sexpr)
- [ ] The language server: `library.rs`'s outline for pythonic, and a
      `convert` code action
- [x] Zed: the tree-sitter grammar reads both syntaxes, by the `#lang`
      line (`apps/editors/tree-sitter-provable-lisp`, with a scanner for
      the end of a pythonic form), and the extension's queries cover
      pythonic: highlighting, outline, run buttons, brackets, indentation,
      `#` for comment toggling. `canon check --only` and `canon advise`
      take a pythonic file's names as it writes them. Not tried in Zed
      itself yet (`apps/editors/zed/dev.sh`)
- [x] Suggestion buttons add their edit to a pythonic buffer (through
      sexpr and back, so the buffer comes back in the canonical layout)
- [x] The lessons in both syntaxes: written once, in sexpr
      (`docs/lessons/typed/`); the pythonic lesson is made from it by
      `apps/web/lesson-syntax.js` (code blocks and code spans converted;
      `{=text=}`, `{=one=|=other=}` and `:::sexpr` / `:::pythonic` for what
      must not be, or must differ). `test/lessons.mjs` runs both. The page
      runs a lesson in sexpr either way and converts at its edges
- [ ] In a pythonic lesson: an error's underline at its expression (the
      form is marked, not the expression), and canon's output in pythonic

## 4. Output and docs

- [ ] The panel shows the terms of checkpoints and suggestions in the
      buffer's syntax (a printer call; the protocol stays sexpr)
- [ ] `docs/language.md`: a section on syntaxes, with the table of rows;
      `canon guide syntax`
- [x] Highlighting: a tree-sitter grammar for pythonic (section 3); the
      page's CodeMirror mode
- [ ] ADR 0010 to accepted, with what changed on the way

## Later, each on its own

- Rows for hints (a goal's hints as a block)
- A reading for `'x`
- `--syntax` for the terms in `canon check`'s own output
