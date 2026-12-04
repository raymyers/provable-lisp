# Agent guide: Provable Lisp

Provable Lisp is a typed Lisp with an ACL2-style automatic prover (the
"waterfall"). Every proof it finds is emitted as a Metamath Zero (MM0) proof
and re-checked by `mm0-c`, so nothing in the prover is trusted. The command is
`provable` (Rust). `README.md` is the user-facing overview and `docs/language.md`
is the language guide. Read those before changing behaviour.

## Layout

- `src/provable/`: the `provable` crate (CLI, prover, kernel, LSP, wasm build,
  extraction). `src/provable/PORT.md` logs the port from JS.
- `src/theories/acl2.mm0`, `.mm1`: the base logic. Together with mm0-c, these
  are **the trusted base**. `acl2.mmb` is generated (gitignored).
- `src/lib/base.provable`: Base, the library every file sees (compiled into provable).
- `apps/web/`: the browser editor and lessons page (provable as wasm, CodeMirror
  from `apps/web/vendor-src`). `apps/editors/`: the Zed extension and the
  tree-sitter grammar.
- `docs/`: `language.md`, `guides/` (compiled into `provable doc`), `lessons/`,
  `adr/` (decisions), `plans/` (work plans with tick boxes), `trials/` (agent
  trials against ACL2), `notes/` (research notes, debug scripts).
- `test/`: `spec/` (feature cases), the gate, `bench/` (benchmarks with
  baselines), `extract/`.
- `examples/`: Provable Lisp programs (Advent of Code 2026).

mm0 itself (mm0-rs, mm0-c and the `mm0b_parser`/`mm0_util` crates) is a
dependency, pinned to one revision in **three places that must change
together**: `src/provable/Cargo.toml`, `flake.nix` (input `mm0`), and `build.sh`
(`MM0_REV`), plus `MM0_REV` in `.github/workflows/provable-lisp-pages.yml`.
Don't patch mm0. If it must change, that's a decision for the user.

## Environment

The machine runs tools through Nix. Node, npm, emcc and mm0-rs are **not** on
the default PATH.

- `nix develop` gives rust (with wasm32), node/npm, emcc, mm0-rs and sets
  `MM0_SRC`. This is the easiest route.
- Without it: `export PATH="$(src/provable/toolchain.sh):/nix/var/nix/profiles/default/bin:$PATH"`
  for cargo; node is any `/nix/store/*-nodejs-*/bin` (the gate pins one);
  `nix shell nixpkgs#nodejs nixpkgs#emscripten` for npm and emcc.
- `./build.sh` fetches mm0 into `.deps/mm0` and builds mm0-rs into
  `.deps/target` when `MM0_SRC`/`MM0RS` are unset. Run it first in a fresh
  checkout: provable's `build.rs` needs mm0-c's source, and `kernel.rs` embeds
  `acl2.mmb`.
- ACL2 8.7 is in the Nix store, not on PATH (`ls -d /nix/store/*-acl2-8.*/bin/acl2`).
  Pipe events and then `(good-bye)` into it to get reference goal names and
  checkpoints to compare with provable's waterfall. Docker is not available.
- SBCL comes from `test/extract/toolchain.sh` (Nix) for the extraction tests.

## Build and test

```sh
./build.sh                                   # src/theories/acl2.mmb, apps/web/wasm/
(cd src/provable && cargo build --release)      # src/provable/target/release/provable
apps/web/build.sh                            # the site (provable.wasm, CodeMirror, lessons)
test/waterfall-gate.sh                       # the gate: every commit passes it
test/waterfall-gate.sh --quick               # build, cargo test, spec, lessons
node test/spec.mjs --grep NAME               # some spec cases (PROVABLE=... to pick a binary)
```

The gate runs its steps in parallel. Run it on an idle machine, because spec
cases can time out under load. Benchmarks are ratchets against
`test/bench/baseline/*.tsv`: nothing proven may stop proving. Use `--bless`
only when the user agrees that a baseline changes.

Feedback in the editor: every error, warning and gate line a form prints
must reach a mark on the page. `test/feedback-sweep.mjs` (in the gate) checks
this over the spec cases. An error may name a part of its form rather than the
form (a constructor, an impl's method). `lineTargets` in `apps/web/forms.js`
puts it on its form; keep new errors within that rule, or extend it. The
language server marks by form (`unit_report` in `src/provable/src/lsp.rs`).

Spec cases (`test/spec/*.provable`, format in `test/spec/README.md`) are the
feature contract. A new feature comes with a case. A `todo` case that starts
passing fails the run until its `todo` line is removed.

## Direction and decisions

- ADR 0003 (`docs/adr/0003-committed-waterfall.md`) sets the course: typed
  Provable Lisp with **ACL2 names** for events and hints, globally enabled rules, a
  committed (non-backtracking) waterfall, lossy steps gated by the tester, and
  search only in an advisor that suggests verified edits. Prefer ACL2's names
  and behaviour where there is a choice. Breaking Provable Lisp's older surface syntax
  is fine.
- Record decisions as ADRs in `docs/adr/` (numbered). Work plans go in
  `docs/plans/` with tick boxes, updated as items are done.
- **Changing the trusted base** (`src/theories/acl2.mm0`, or anything mm0-c
  trusts) needs an ADR and the user's decision. A new axiom is never a quick
  fix. Proved lemmas added to `acl2.mm1` are fine, then rerun `./build.sh`.
- Known gaps and pending decisions live in `docs/adr/0006-prover-gaps.md`.
  Keep it current as items are decided or done.

## Conventions

- Commit messages: one line saying what now works, in the user's terms (see
  `git log`), not which files changed.
- Error codes (`E0xx`) are documented in `src/provable/src/codes.rs`. Messages
  say what is wrong and how to fix it.
- The Zed extension's grammar `rev` (`apps/editors/zed/extension.toml`) must
  be a pushed commit that contains the grammar.
