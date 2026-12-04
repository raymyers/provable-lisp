# From "canon" to "provable", and from `.lisp` to `.provable`

Goal: nothing in the repository is named `canon` or `cannon` any more: no
folder, file, command, identifier, environment variable or prose. Every
Provable Lisp source file has the extension `.provable`; `.lisp` is left
only on files that are Common Lisp or ACL2.

The counts below are from `main` at 939d4c3 (2026-12-04).

## What there is to rename

| What | Where | How many |
| --- | --- | --- |
| The word `canon` in file contents | whole repository | 3189, in about 290 files |
| `Canon` (the tool's name in prose, `CanonError`, `Fail::Canon`, `Body::Canon`) | docs, `src/canon/src` | 409 |
| `CANON`, `CANON_*` (environment variables) | tests, scripts, `src/canon/src`, lessons | 163 |
| `cannon`, `cannon-lisp` | old ADRs, plans, trial READMEs, `docs/notes/debug-scripts` | 18 |
| Files with the extension `.canon` | `test/spec` (33), `test/bench` (about 60), `docs/trials` (about 45) | 140 |
| Files with the extension `.lisp` | see the table below | 32 |
| The folder `src/canon`, the crate and the binary `canon` | `Cargo.toml`, `build.sh`, `flake.nix`, the workflow, `.zed/`, every test | 1 folder, 53 path references |
| `docs/trials/2026-11-27-store/canon/`, `docs/adr/0001-canon-proof-core.md`, `docs/notes/canon-prover-difficulties.md`, `apps/web/canon.wasm` | | 4 paths |

`canonical` (32 uses: the canonical layout of a syntax) is an English word
and stays. The final check (stage 9) must let it through.

### The `.lisp` files

| Files | What they are | After |
| --- | --- | --- |
| `src/lib/base.lisp` | Base, Provable Lisp | `base.provable` |
| `apps/web/examples/{broken,merge,rev,rle,sort}.lisp`, `rev.pythonic.lisp` | Provable Lisp | `.provable`, `rev.pythonic.provable` |
| `test/extract/programs/values.lisp`, `imports/{core,left,main,right}.lisp` | Provable Lisp (inputs of extraction) | `.provable` |
| `examples/advent-of-code-2026/{01,02}/solution-core.lisp` | Provable Lisp | `.provable` (as `03` already is) |
| `examples/advent-of-code-2026/*/solution-wrapper.lisp`, `*/extracted/*.lisp` | Common Lisp | stay |
| `docs/notes/{fold,imp}-real-acl2.lisp`, `docs/trials/2026-11-27-store/acl2/*.lisp`, `test/bench/{generalize,store}/acl2.lisp` | ACL2 | stay |

## Decisions

The user took all nine proposals (2026-12-04), with two changes, written
into 5 and 6 below: the Advent examples' extracted files and wrappers are
the user's to update, and the browser's stored data starts fresh.

1. **The command.** Proposed: the binary is `provable` (`provable check
   FILE`, `provable lsp`, `provable convert`). The crate and its folder are
   `provable` and `src/provable`.
2. **The tool's name in prose.** "Canon" as a proper noun (the checker, the
   prover) becomes "Provable Lisp" where the language is meant and
   "`provable`" where the command is meant. Proposed: no new proper noun.
3. **Rust identifiers.** `CanonError` → `Error` (it is already
   `canon::syntax::CanonError`, so the module says whose), `Fail::Canon` →
   `Fail::Checker`, `Body::Canon` → `Body::Provable`, `canon_term` →
   `term`. These are guesses from the names alone: to be confirmed
   against the code in stage 3.
4. **Environment variables.** `CANON` (the binary for tests) → `PROVABLE`;
   `CANON_DEBUG*`, `CANON_WF_*`, `CANON_SUGGEST_DEBUG` and the rest →
   `PROVABLE_*`. Proposed: no fallback to the old names (they are for
   developers and tests, all in this repository).
5. **What extraction writes.** The Common Lisp it generates has packages
   `:canon-prelude` and `:canon-user` and functions `canon-show-*`,
   `canon-default`. Proposed: `:provable-prelude`, `:provable-user`,
   `provable-show-*`. The checked-in `extracted/` folders of the Advent
   examples and their `solution-wrapper.lisp` files are **not touched by
   this plan**: the user regenerates and edits them. Until then they keep
   the old names and still agree with each other.
6. **What the browser has stored.** `localStorage` keys `canon-editor-text`,
   `canon-editor-ui`, `canon-lessons:*`. New keys `provable-*`, and
   nothing is copied from the old ones: saved buffers and lesson progress
   start fresh.
7. **The Zed language server's id.** It is `canon`, and users' settings say
   `lsp.canon.binary.path`. Proposed: `provable`, with a line in the
   extension's README; the only users are us.
8. **History.** Accepted ADRs, finished plans (`0003`, `0004`) and the
   trials' logs are records of what was done under the old names. Proposed:
   their *prose* is left as written, with a short `README.md` in
   `docs/adr/` and in `docs/trials/` (neither has one) saying the tool
   was called Canon and its files `.canon` until this plan. Their *files* are renamed
   like all others (`SPEC.canon` → `SPEC.provable`,
   `0001-canon-proof-core.md` keeps its number and becomes
   `0001-proof-core.md`), and commands quoted in them are updated only
   where a test still runs them. If the user wants the prose rewritten
   too, that is stage 8b.
9. **Does the tool care about a file's extension?** Today it does not,
   except to tell a file from a list of names after `--steps`
   (`main.rs`), and `extract.rs`'s stem. Proposed: keep it that way, and
   have those two places know `.provable` only.

## Executing this plan

Read `AGENTS.md` first: it has the environment (tools come from Nix), the
build and gate commands, and the commit convention.

**The numbers to hold.** The gate on the starting commit prints the lines
below. After every stage it must print the same numbers; only names in
the lines may change. A number that moves means the rename broke
something: find it, do not adjust the expectation.

```
cargo test: 67 passed
spec: 514 passed, 0 failed, 0 todo, 0 newly passing
typed lessons: all typed lessons behave as written
isaplanner-iso: 80 of 86 proven (baseline 80)
isaplanner-cum: 80 of 86 proven (baseline 80)
lemmas-A: 22 of 22    lemmas-B: 8 of 10    store-types: 13 of 13
generalize: 5 of 5    compiler-01: 25 of 25    stack: 7 of 7    stack-nested: 7 of 7
suggest-bench: top proves 9 of 10, file proves 10 of 10
--bare: 22 of 22 proven; with hints: 22 of 22 proven
require-store: ok (12 statements match ..)
extract-run: 6 programs run alike
syntax: 2 pairs convert both ways, 664 corpus chunks round-trip
feedback sweep: every line reaches a mark (522 files)
names: ok (nothing is called canon, and .lisp is Common Lisp or ACL2)
browser tests: 9 passed
GATE OK
```

**Rules.**

- One stage at a time, in order. Finish a stage, run the full gate
  (`test/waterfall-gate.sh`, not `--quick`), commit, tick its boxes in
  this file in the same commit, then start the next.
- Never replace the bare word across the repository in one pass. Each
  stage replaces specific things (an extension, a path, an identifier, a
  variable), by a script that names its patterns. Before and after each
  script, compare `git grep -c` for the pattern, and read the diff's
  `--stat` for files that should not be in it.
- `canonical` and `canonicalize` are English and stay. After every
  scripted pass run `git grep -n "provableical\|provableize"`: it must
  find nothing.
- Renames are `git mv`, so history follows the file.
- Never `--bless` a baseline. `test/bench/baseline/*.tsv` name files:
  their keys are renamed with the files, by the same script.
- The gate runs its steps in parallel and two slow spec cases
  (`guide-rules-misoriented-loops`, `guide-advise-induct-hint`) time out at
  60 s on a busy machine. If the spec reports one or two failures, run
  `node test/spec.mjs | grep -A6 "^  FAIL"` alone (with the binary's
  variable set) and look for `timed out`; if that is all, rerun the gate
  with nothing else running. Any other failure is real.
- Where a name in this plan is marked a guess (decision 3), read the code
  and choose; write the choice into this file.

**Not to do.**

- Do not push, and do not change the Zed grammar's `rev`
  (`apps/editors/zed/extension.toml`): it must be a pushed commit, so the
  user sets it after pushing. Say so at the end.
- Do not touch `examples/advent-of-code-2026/*/extracted/` or
  `*/solution-wrapper.lisp` (decision 5), `src/theories/` (the trusted
  base), or the mm0 revision pins beyond the folder name in their comments.
- Do not rename the Common Lisp and ACL2 `.lisp` files of the table.
- Stage 10 and the "by hand" item of stage 7 are the user's. Leave their
  boxes open and list them in the final report. Nothing outside the
  repository is changed or deleted.
- Do not rewrite the prose of history files (decision 8); stage 8b is not
  to be done.

**Stop and ask** if a stage cannot reach the numbers above after a real
attempt, if a rename seems to need a change to the trusted base or to
mm0, or if two decisions here contradict each other in practice.

## Order

One stage is one commit (or a few), and the gate passes after each. The
order puts the mechanical, high-volume renames first, while the names
inside the code are still stable, and the names users see last, so that a
half-done migration is never visible in the editor or the docs.

### 0. Decide

- [x] The user takes or changes the nine proposals above
- [x] A branch, `rename-to-provable`, with this plan as its first commit.
      Nothing else lands on `main` until it merges: almost every file is
      touched, so parallel work conflicts

### 1. File extensions: `.canon` and `.lisp` to `.provable`

Data only: the binary is still `canon`. Done first because it is the
largest change by file count and the easiest to check (the gate's numbers
must not move).

- [x] `git mv` the 140 `.canon` files and the 14 Provable Lisp `.lisp`
      files of the table. Not the Common Lisp and ACL2 files
- [x] Inside spec cases: `main.canon`, `lib.canon`, `;;; file NAME.canon`,
      `$ canon check main.canon` and the expected output that names the
      file (`(gate main.canon ..)`): 770 uses of `main.canon` alone. One
      scripted pass, then the spec must report the same 514 passing
- [x] `import` lines in every renamed file and its importers
      (`../../isaplanner/defs.canon`, `"lib.lisp"`)
- [x] The tools that pick files by extension: `test/spec.mjs`,
      `test/feedback-sweep.mjs`, `test/syntax.test.mjs` (its walk),
      `test/bench/suggest/make.mjs`, `test/bench/variants/run.mjs`,
      `test/extract/run.sh`, `test/require-store.test.mjs`,
      `test/waterfall-gate.sh` (the bench jobs), `apps/web/incremental-test.mjs`,
      `apps/web/serve.js`, `apps/web/build.sh` and the page's example list
- [x] `src/canon`: `BASE_SOURCE` / `BASE_NAME` (`base.lisp`), the
      `--steps` test in `main.rs`, `extract.rs`'s `stem` and its test,
      `require.rs`'s scratch file name, usage messages
- [x] Baselines and result tables that name files (`*.tsv` under
      `test/bench`)
- [x] The Zed extension: `path_suffixes = ["provable"]` only, and the
      README's sentence about claiming `.lisp`. The grammar's
      `package.json` `file-types`
- [x] Gate: every count as before the stage

Done 2026-12-04. The syntax test's corpus is 664 chunks, not 666: its walk
read every `.lisp` file, which took in the two ACL2 files of `test/bench`
(`generalize/acl2.lisp`, `store/acl2.lisp`); it now reads `.provable` only.
The extension sweep did not touch the history files of decision 8 (their
prose names `.canon` as written); `lsp.canon`/`language_servers.canon` wait for stage 7.

### 2. The folder, the crate and the binary

- [x] `git mv src/canon src/provable`; `Cargo.toml`: package and `[[bin]]`
      and `[lib]` name `provable`; `Cargo.lock`
- [x] `use canon::` → `use provable::` in `main.rs` and the wasm entry
- [x] Every path `src/canon/target/release/canon`: `build.sh`,
      `flake.nix`, `.github/workflows/provable-lisp-pages.yml` (cache
      `workspaces`), `.zed/tasks.json`, `apps/editors/zed/src/lib.rs`
      (`BUILT`, the `name = "canon"` test), `apps/web/build.sh`, every
      test's default binary path, `AGENTS.md`, `toolchain.sh` references
- [x] `$ canon ..` in the spec cases' command lines and in
      `test/spec.mjs`'s runner; the child process `canon advise-check`
      (`advise.rs` starts itself by name)
- [x] The three places the mm0 revision is pinned mention the folder:
      keep them in step (`AGENTS.md` lists them)
- [x] Gate

Done 2026-12-04. The binary's own name in the Zed tasks and `worktree.which` moved
with it; the server id and task labels wait for stage 7.

### 3. Names inside the Rust code

- [x] `CanonError`, `Fail::Canon`, `Body::Canon`, `canon_term` and any
      other identifier with the word (decision 3)
- [x] Comments and doc comments in `src/provable/src`
- [x] Messages the tool prints that say `canon` (usage lines, "run
      `canon guide ..`", error texts), and the spec cases that expect them
- [x] `docs/guides/` (compiled into `provable doc`) and `docs/language.md`:
      the command in every example
- [x] Gate

Done 2026-12-04. Chosen from the code: `CanonError` → `Error`,
`Fail::Canon` → `Fail::Checker`, `Body::Canon` → `Body::Provable`,
`canon_term` → `term` (a method of the proof session, no clash),
`canon_name` (a closure in `proof.rs`) → `source_name`, `lossy.rs`'s local
`canon` map → `renaming`. Left for their stages: `CANON_*` and the temp
prefixes (4), `canon-prelude` and the rest of what extraction writes (5),
the wasm module and exports `canon_*` (6). The language server's name and
diagnostic source are now `provable`.

### 4. Environment variables

- [x] `CANON` → `PROVABLE` in the gate, every `test/*.mjs`,
      `test/browser-tests.sh`, `apps/web/*-test.mjs`, `apps/web/lesson-build.mjs`
- [x] `CANON_DEBUG*`, `CANON_WF_DEBUG`, `CANON_WF_WALK`,
      `CANON_SUGGEST_DEBUG`, `CANON_ADVISE_DEBUG`, `CANON_REPORT_DEBUG`,
      `CANON_PROFILE`, `CANON_B` → `PROVABLE_*`, in `src/provable/src`,
      `docs/notes/debug-scripts`, and the lessons that teach
      `CANON_WF_DEBUG=1` (`docs/lessons/typed/`, inside a `{=..=}` mark)
- [x] Temp directory prefixes (`canon-spec-`, `canon-lsp-`, `canon-sg-`,
      `canon-variants-`)
- [x] Gate

Done 2026-12-04. `suggest/run.mjs`'s `--canon` flag is `--provable`.

### 5. Extraction's output

- [x] `extract.rs` and the prelude it writes: package and function names
      (decision 5)
- [x] `test/extract/` expectations. Not
      `examples/advent-of-code-2026/*/extracted/` and not the
      `solution-wrapper.lisp` files (decision 5)
- [x] Gate (`extract-run: 6 programs run alike`)

Done 2026-12-04: `provable-prelude`, `provable-user`, `provable-show-*`,
`provable=`, `provable-size`, `provable-default`, `provable-load`. The Advent
examples' `extracted/` folders and wrappers still use the old names: the
user regenerates them (decision 5).

### 6. The web editor and the lessons page

- [x] `canon.wasm` → `provable.wasm`, `canon-wasm.js` →
      `provable-wasm.js`, `loadCanon`, the wasm exports (`canon_convert`,
      `canon_free`, ..: named in the Rust wasm entry and called from the
      page, so both sides change in one commit), `window.canonEditor` → `window.provableEditor`
      (the browser tests drive the page through it: 38 uses), the events
      `canon-load` / `canon-loaded`, CSS classes and ids with the word
- [x] `localStorage` keys, renamed with no copy (decision 6)
- [x] Texts the page shows
- [x] The Pages workflow's build and publish steps
- [x] Gate (`browser tests: 9 passed`)

Done 2026-12-04: `provable.wasm`, `provable-wasm.js`, `loadProvable`, the exports
`provable_*` and the import module `provable`, `window.provableEditor`,
the events `provable-load`/`provable-loaded`, the CSS class `provable`, the
localStorage keys `provable-editor-*` and `provable-lessons:*`. The bare
word in `apps/web` (comments, variables) became `provable`.

### 7. The Zed extension and the language server

- [x] `[language_servers.canon]` → `provable`, its name "Canon", the
      settings key in the README, `.zed/settings.json`
- [x] `tasks.json` (both copies): the command
- [x] Queries and grammar comments that say canon
- [x] A new grammar `rev` after the commit is pushed (`AGENTS.md`): the user's Done 2026-12-04: rev is 08a3f60 (pushed main).
- [x] `test/lsp.test.mjs`
- [ ] By hand: install the dev extension, open a `.provable` file in each
      syntax

Done 2026-12-04 except the two open boxes, which are the user's: the grammar's
`rev` is not touched, and the Zed extension was edited but not built (it
needs rustup's `wasm32-wasip2`).

### 8. Prose

- [x] `README.md`, `AGENTS.md`, `package.json`, `docs/language.md`,
      `docs/guides/`, `docs/lessons/` (and the lessons test, since lesson
      text is converted and checked), `docs/design/`, `test/bench/README.md`
- [x] Rename `docs/adr/0001-canon-proof-core.md`,
      `docs/notes/canon-prover-difficulties.md`,
      `docs/trials/2026-11-27-store/canon/`, and fix the links to them
- [x] `docs/notes/debug-scripts/*.mjs`: they point at
      `/Users/Apple/dev/mm0/cannon-lisp`, a path that no longer exists.
      Fix to the repository root, or delete the ones that no longer run
- [x] The note about the old names (decision 8), in `docs/adr/` and
      `docs/trials/`
- [ ] 8b, only if the user wants it: rewrite the prose of accepted ADRs,
      finished plans and trial logs

Done 2026-12-04 (8b not done, by the plan). The five debug scripts that imported
the old JavaScript prover (`src/*.js`, gone since the Rust port) were deleted
and `docs/notes/imp-compiler-challenges.md` says so; `patch.mjs` and `run.sh`
stay. The design B trial's guide `cannon-lisp-core.md` is
`provable-lisp-core.md` too. Links to renamed files were fixed in the history
files (ADR 0003, the design B README); their prose is as written.

### 9. The check that it stays done

- [x] A step in `test/waterfall-gate.sh`: `git grep -il 'cann\?on'` and
      `git ls-files | grep -i 'cann\?on'` find nothing outside an allow
      list. The list: the word `canonical`; the history files of decision 8
      (by path); the Advent examples' `extracted/` folders and wrappers, until
      the user has updated them; this plan
- [x] The same step fails on a tracked `.canon` file, and on a `.lisp`
      file outside the list of Common Lisp and ACL2 files in the table
- [x] `docs/plans/0005-syntaxes.md` and ADR 0010: the sentences about
      extensions

Done 2026-12-04: `test/names.sh`, called by the gate (also with `--quick`). Its allow
list is the one above, with `docs/plans/0005` as a finished plan too and the
script itself. ADR 0010 already said the extension is `.provable`; it and
plan 0005 now say who was called what.

### 10. Outside the repository

Not changed by a commit; each needs the user.

- [ ] The GitHub repository is already `provable-lisp`. The Pages URL and
      anything linking to `canon.wasm` there
- [ ] The dev extension installed in Zed still points at
      `~/dev/mm0/cannon-lisp/editors/zed/dev/extension`: reinstall from
      this repository
- [ ] The old checkout `~/dev/mm0/cannon-lisp`: remove it or leave it, the
      user's call
- [ ] Anyone with `canon` on their PATH or in a shell alias, and the
      agent memory notes that say `canon`

## Risks

- **A scripted replace that goes too far.** `canonical`, and file names
  inside expected output, are the two traps. Each stage's replace is a
  script kept in the commit message or under `docs/notes/`, run on a clean
  tree, and reviewed as a diff of counts (`git grep -c` before and after)
  rather than by eye.
- **Expected output that names files.** A spec case passes only if the
  file name in `(gate main.provable ..)` matches the file written, so
  stage 1 changes both in the same pass. The spec's pass count is the
  check.
- **Baselines keyed by file name** (`test/bench/*.tsv`): a renamed file
  with an old key reads as a new, unbaselined benchmark. The gate's bench
  lines must print the same numbers after stage 1.
- **The gate under load.** Two slow spec cases time out at 60 s when the
  machine is busy (seen 2026-12-04). A failure in those two after a rename
  is rerun on an idle machine before it is believed.
- **Long-lived branch.** Stages 1 and 2 touch nearly every file. They
  should land within a day of each other, with no other work in between.
