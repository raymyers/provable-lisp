# ADR 0008: Extraction: a file's `#extract` directive and `canon extract`, types and defuns to other languages

- Status: accepted (2026-12-01); amended the same day: the `#extract` directive (points 1 and 2) is replaced by `--target`, see Amendment
- Date: 2026-12-01

## Context

A Canon file is proved, but the code runs only inside `canon` (the
interpreter behind `canon run`, or the wasm build in the web editor). The
point of proving industrial code is to run it in the language of the system
around it, so a file needs a way to say which languages it extracts to, the
way it says which dialect it is: `#lang provable-lisp`. ADR 0001 kept an
ACL2 exporter for the first, JavaScript core; the Rust rewrite dropped it.
What the rewrite has now is the right source for any exporter: the elaborated
[`Program`](../rust/src/elab.rs), where every type is resolved (aliases
expanded, inference metas zonked) and every `defun` is a core `Expr` —
exactly what was checked, not the text it was written in.

The reader (`rust/src/syntax.rs`) treats only `#lang` as a header line; any
other `#...` line reads as stray symbols and fails later, so `#extract` needs
reader support. Toolchains in this repo come from Nix (`rust/toolchain.sh`
builds the Rust toolchain with fenix; `editors/zed/dev.sh` gets tree-sitter
with `nix shell nixpkgs#..`), and the runtimes that test extracted code —
SBCL for Common Lisp — come the same way.

## Decision

1. **The `#extract LANG` directive, read like `#lang`.** On the header lines
   before the first form (after comments and blank lines, where `#lang`
   sits), zero or more `#extract LANG` lines, each naming a target language;
   the reader records them in `FileInfo::extracts`. A language canon does not
   know, or a line after the first form, is E001 at the line, as an unknown
   `#lang` is. The same reader serves the wasm build, so the web editor
   accepts the directive too.

2. **`canon extract FILE [LANG] [-o DIR]`** (`rust/src/main.rs`). With no
   LANG, the languages of FILE's `#extract` lines (an error if it declares
   none); with one, just that one. Extraction walks the import closure of
   FILE — base.lisp included — and emits one target file per Canon file, in
   dependency order, so an `import` maps to the target's load. Without
   `-o`, the closure prints to stdout, each file under a `;;;; name.lisp`
   header; with `-o DIR`, each is written to `DIR/<name>.<ext>`.

3. **What is extracted:** the closure's `deftype`s, `defun`s (a `(mutual
   ..)` group as its member defuns), and — only because defuns can take
   them — `definterface`/`defimpl`, as the compile-time bundles described
   below. `defthm` and `defprop` are proofs, not code, and are not extracted
   (turning them into target-language tests is a later ADR). `defalias` does
   not survive elaboration; types are emitted expanded, as checked.

4. **The extractor is `rust/src/extract.rs`: a `Target` trait and a
   registry, one module per language, starting with
   `rust/src/extract/common_lisp.rs` (`common-lisp`).** Adding a language is
   one module plus one registry line. It renders the elaborated `Program` of
   `load(FILE)` — per file, its `TypeDef`/`Ctor`s, `Iface`s/`Impl`s, and
   defs in `def_order`, each def from its core `Expr`/`Ty` — never from
   source text, so names, types and template arguments are the ones that
   checked. No new dependency, so the wasm build can extract too (a "copy as
   Common Lisp" in the web editor comes free).

5. **The Common Lisp mapping.** Names are already kebab-case and are used
   as-is. A `deftype` with one constructor (a record) becomes a `defstruct`
   (constructor, predicate, field accessors); with several, one `defstruct`
   per constructor plus a `(deftype Name (or ..))`; type parameters drop out
   (Common Lisp is dynamic) and stay as a comment. Built-in types map to
   CL primitives where they coincide: `Nat`/`Int` → `integer`, `Bool` →
   `boolean` (`true`/`false` → `t`/`nil`), `String` → `string`, `(List A)` →
   `list` with `nil`/`cons` as themselves. Where CL's semantics differ from
   Canon's — truncating Nat `-`, `(/ x 0) = 0`, `(% x 0) = x` (CL's `/`
   returns rationals and signals on 0), `size`, `??`, `implies`, and the
   `Maybe`/`Unit`/`IO` types — a small per-target prelude, emitted with the
   base file, defines them with Canon's semantics.

6. **Defs and expressions.** `defun` → `defun`; `:measure` is dropped (CL
   does not check termination — that is what `canon check` proved). A
   function parameter `(-> A B)` becomes an ordinary CL function argument:
   a call passes `#'f` for a def, `(lambda (..) ..)` for a `fn`, the
   parameter through. An interface parameter becomes a bundle: the
   `definterface` is a `defstruct` with one slot per method, the `defimpl` a
   `defun` returning `make-..`, and `(O.m x ..)` compiles to
   `(funcall (iface-m o) x ..)`. `match` → `cond` over constructor
   predicates binding fields through the accessors; `if` → `if`, `let` →
   `let*`, the comparisons and `and`/`or`/`not`/`=` → CL's, `+`/`*` →
   `+`/`*`, `print` → `format t`. `main` extracts like any def, so
   `sbcl --script DIR/main.lisp` runs what `canon run FILE` runs.

7. **Toolchains stay Nix's.** The Rust toolchain is unchanged
   (`rust/toolchain.sh`). A `test/extract/toolchain.sh` puts SBCL on the
   PATH the same way `editors/zed/dev.sh` gets tree-sitter — a
   `nix build nixpkgs#sbcl` into a GC-rooted `.toolchain-sbcl`, or
   `nix shell` — used only by the test below; future targets' runtimes come
   from nixpkgs the same way. Nothing toolchain-sized is committed.

8. **Tests.** `test/spec/29-extract.canon` drives `canon extract` in the
   spec suite: `expect:` patterns on the printed Common Lisp, `creates:`
   with `-o`, and E001 for an unknown `#extract` language or one after a
   form. The gate (`test/waterfall-gate.sh`, a new step) extracts a spec
   file to Common Lisp and runs it under SBCL from the Nix toolchain,
   diffing stdout against `canon run` of the same file; without SBCL the
   step prints "skipped", like the browser tests without Playwright — not a
   failure.

## Amendment (2026-12-01): `--target`, no `#extract` directive

The target language is an option of the command, not a line of the file:
`canon extract FILE [--target LANG] [-o DIR]`, with `common-lisp` the
default. The `#extract` directive of points 1 and 2 is removed: the reader,
`FileInfo`, the editors' readers and the tree-sitter grammar know only
`#lang` again. Which language a file is extracted to is the build's choice,
not something the file itself needs to say; one place to say it is
simpler than two, and a header line every reader of a file must skip is
cost for every consumer (checker, language server, web editor, grammar).
An unknown `--target` is E001. Where the text below speaks of `#extract`
lines, read `--target`.

## As built (2026-12-01)

Running the extracted code under SBCL against `canon run` settled points 5
and 6 further:

- **Packages.** The runtime is the package `canon-prelude`, emitted with the
  base file. The code is in `canon-user`, which uses `common-lisp` and the
  prelude and *shadows* every `common-lisp` symbol the extraction defines
  (`rust/src/extract/cl-symbols.txt`, the 978 external symbols, from SBCL).
  Base's `append` and `nth` keep their names, which a plain `defun` could
  not do (SBCL's package locks). A `common-lisp` operator the code needs
  under a shadowed name is written `cl:op`.
- **Names.** Common Lisp reads names without case, and a struct defines
  `make-c`, `c-p`, `copy-c` and `c-field`. Two Canon names that become one
  Common Lisp name in one namespace, or one the prelude defines, are E040
  (a new code, `canon explain E040`). Variables named by `common-lisp`
  symbols (`t`, `list`) get a `%` suffix, since `t` cannot be bound.
- **Constructors are positional:** `(:constructor make-point (x y))`.
- **`=`, `size` and `print`.** `=` is `=` at numbers, `eq` (as Booleans) at
  `Bool`, and else the prelude's generic `canon=`, with a method per struct:
  `equalp` would compare strings without case. `nil` is false, the empty
  list and `none`, so `print` shows a value by its static type, with a
  `canon-show-..` function per type (taking the show functions of its type
  parameters), as `canon run` prints it. `size` of a `Bool` is 0 where the
  type says so; a `Bool` inside a polymorphic value counts as the empty
  list (a known difference). `print` at a type variable shows the value
  as Common Lisp does.
- **Files.** With `-o DIR`, each file loads Base and its imports once,
  relative to itself (`canon-load`, in `cl-user`), so it runs from any
  directory and an import diamond loads once. The file asked for ends with
  `(main)` when there is a `main`.
- **The gate's step** is `test/extract/run.sh`: the programs in
  `test/extract/programs/` and the spec suite's `canon run` cases are
  extracted with `-o`, run with `sbcl --script`, and their output compared
  with `canon run`'s.

## Alternatives

- **Extract from source text, not the elaborated `Program`.** That keeps the
  original formatting, but re-does the name resolution, alias expansion and
  inference the elaborator already did and that were checked — two sources
  of truth. (Reading text for names, as `library.rs` does, is for before a
  file checks; extraction runs after.)
- **`#extract` as a plain comment the CLI scans.** The reader would have to
  pass unknown `#` lines through, and every consumer (checker, LSP, web
  editor) would scan comments itself; a real header directive, error-checked
  at its line, is one place.
- **Monomorphize template arguments** — each call site's def or lambda
  compiled to its own first-order function, as the prover does — instead of
  first-class functions and interface bundles. That duplicates a def per
  call-site combination and cannot express a lambda that captures a value;
  Common Lisp has first-class functions, so bundles keep one def per defun.
- **A separate crate for extraction.** As in ADR 0007's rejected
  alternative: it would need `Program`, `Expr` and `Ty` as a public API
  across crates. The module is small, has no non-wasm dependency, and belongs
  in `canon`.
- **Commit the target runtimes to the repo.** Against the repo's convention:
  toolchains come from Nix and stay out of the tree.

## Consequences

- A file declares its targets once, beside its `#lang`, and `canon extract
  FILE` needs no language argument; the editors can list them from
  `FileInfo::extracts`.
- Extracted code is only as faithful as the mapping: Canon's truncating Nat
  arithmetic and `(/ x 0) = 0` need the prelude, not CL's `/`, and the
  gate's run-diff against `canon run` keeps the prelude honest.
- Proofs do not cross: extracted `defthm`s are not emitted, so the target
  file runs but is not verified there — the verdict stays `canon check`'s.
- The spec suite pins the Common Lisp output, so refactoring the extractor
  cannot change it quietly; each new language gets its own spec file.
- The wasm build extracts too, so the web editor can offer the same output
  without a server round-trip.
