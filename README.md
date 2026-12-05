# Provable Lisp

Provable Lisp is a typed Lisp whose programs and theorems are checked, with an
ACL2-style automatic prover and Metamath Zero (`mm0-c`) as the final judge.
Every proof the prover finds is emitted as an MM0 proof and re-checked by
`mm0-c`; nothing in the prover is trusted.

```lisp
#lang provable-lisp
(defun app ((xs (List A)) (ys (List A))) (List A)
  (match xs (nil ys) ((cons h t) (cons h (app t ys)))))

(defun rev ((xs (List A))) (List A)
  (match xs (nil nil) ((cons h t) (app (rev t) (list h)))))

(defthm rev-rev ((xs (List A)))
  (= (rev (rev xs)) xs))
```

```
$ provable check rev.provable --verdict
(gate rev.provable (proven rev-rev) PROVEN)
(verdict rev.provable PROVEN)
```

`rev-rev` needs no helper lemma: the prover inducts, eliminates destructors,
fertilizes with the induction hypothesis, generalizes and inducts again, as
ACL2 does.

The language is described in the guide, `docs/language.md`.

## The prover

Theorems are `defthm`s, proved by a committed ACL2-style waterfall (ADR
`docs/adr/0003-committed-waterfall.md`). There is no search over proof
steps, and no backtracking.

1. **Test.** The theorem is tested on random values first; a counterexample
   stops it.
2. **Simplify** with every earlier theorem as a rewrite rule. This includes
   backchaining, free-variable matching, a loop-stopper for permutative
   rules, and linear arithmetic.
3. **Induct** on the original goal by the best-scored scheme, merged with
   compatible ones.
4. **Push.** A case simplification cannot close is cleaned and goes through
   destructor elimination, fertilization, generalization and irrelevance
   elimination. Each lossy step is gated by the tester. It is then proved as
   a lemma of its own by a nested induction.

On failure it prints ACL2-style key checkpoints with goal names
(`Subgoal *1/2'`). Hints follow ACL2:

- `:induct`, `:use`, `:in-theory`, `:cases`, `:expand`, `:do-not`,
  `:do-not-induct`, on `"Goal"` or on an induction case;
- `:rule-classes` (`:rewrite`, `:linear`, `nil`) and `:otf-flg`;
- `in-theory` events.

A file is checked top to bottom, after the files it imports, and a theorem
can use only what comes before it.

## Commands

Build: `cd src/provable && cargo build --release` (`src/provable/toolchain.sh` puts cargo on
the path). The binary is `src/provable/target/release/provable`.

| Command | |
| --- | --- |
| `provable check FILE [--verdict] [--only NAME,..] [-o CERT]` | test and prove every item; `--verdict` re-checks the proofs with mm0-c |
| `provable check FILE --steps [NAME,..]`, `--mm0 NAME` | also print how each proved theorem was proved, or the MM0 an item added |
| `provable check FILE --require REQUIRED.provable` | a trial checker: FILE proves each required theorem with exactly its statement |
| `provable advise FILE NAME` | proposes lemmas and hints for a failed theorem, and prints only those it has verified |
| `provable ask FILE 'QUERY'` | `(eval ..)`, `(test ..)`, `(simp ..)`, `(rules f)` |
| `provable audit FILE` | how strong the theorems are: mutation survivors, vacuous hypotheses, uncovered defs |
| `provable run FILE`, `provable explain CODE`, `provable guide TOPIC` | run `main`, explain an error code, print a subguide |
| `provable extract FILE [--target LANG] [-o DIR]` | the file and what it imports as code in another language (`common-lisp`, the default; ADR 0008) |
| `provable lsp` | a language server on stdin and stdout, for editors (below) |

## Editors: Zed and the language server

`provable lsp` (`src/provable/src/lsp.rs`) checks each open file as you type, with the
editor's incremental checker (ADR 0005), and reports:

- errors and warnings where they are;
- a false theorem with its counterexample, and a stuck theorem with its
  key checkpoint, on the theorem's name.

Hovering a theorem's name shows its proof steps, or its checkpoints; any
other name, what it is, as in the web editor. Completion and go-to-definition
cover the file, the files it imports, Base and the built-ins. The
quick fixes add a suggested lemma: once the file is checked, the suggestions
are tried, and the fixes list first the lemmas that make the theorem prove.
ADR `docs/adr/0007-language-server.md` describes the design.

`apps/editors/zed` is a Zed extension that uses it, with a tree-sitter grammar
(`apps/editors/tree-sitter-provable-lisp`) for highlighting and the outline. See
`apps/editors/zed/README.md` to install it.

## The editor

`apps/web/` is a CodeMirror editor that runs `provable` in the browser. It is built
for `wasm32-unknown-unknown` (`src/provable/src/web.rs`; 2.5 MB, 0.8 MB gzipped). The
proof is then re-checked by mm0-c's own wasm build, and the header says so
("verified by mm0-c"). Each item gets a gutter marker, read by shape as well
as colour (`apps/web/marks.css`): ✓ proved (green once mm0-c accepts it), ✗ not
proved or an error, a dashed ring while it is not checked yet, and "!" for
warnings. Hovering a marker shows what `provable check` printed about it.

Beside the code is a panel with three tabs, one shown at a time. Ctrl-1, 2
and 3 pick a tab on a Mac (Alt-1, 2, 3 elsewhere), and Ctrl/Alt-0 or ⟩ hides
the panel. F6 moves between the code and the panel. In the code (and in the
lessons' cells), Tab and Shift-Tab indent and de-indent the selected lines;
Esc, then Tab, moves the focus on. The panel's edge drags,
or takes the arrow keys, to resize it.

- **Problems** lists every item with its marker and, in one line, why it
  failed: "false: xs = (list 0), ys = (list 1)", "stuck at Subgoal *1/1': ..",
  "E002 · unknown function lenn". The tab counts the problems, and "All" /
  "Problems" filters the list. F8 and Shift-F8 in the code move to the
  next or previous problem. Opening an item (its row, its marker, or F8)
  shows only what is needed (`apps/web/editor.js`):
  - **Why it stopped.** For a stuck theorem, the goal it is stuck at
    (`where`, `given`, `prove`) and the call that cannot open ("(rv t
    (cons head nil)) can't open: t is unknown"). For a false one, the
    counterexample. For an error, its message, its code (hover for `provable
    explain`) and a link to its line. The earlier checkpoints and the lines
    as provable printed them are under "Details"; the raw `provable check` output
    is at the foot of the list.
  - **A failed theorem's suggestions.** The best one, with "Add lemma" or
    "Add hint", and the others under "N more suggestions". "Add lemma" puts
    the suggested `defthm` before the theorem, and "Add hint" adds the hint
    to its `:hints`, merged with an entry for the same goal. Opening the
    item also checks the suggestions, in a second worker: each lemma is
    proved, then the theorem with it (`provable check --suggest full`). The
    heading then says "This lemma makes it prove" when one does. The main
    check and mm0-c never wait for this, and an edit cancels it. Each edit
    is one undo step, and is checked like any edit.
  - **A proved item's details.** "Steps" shows how the waterfall proved a
    theorem, and "MM0" the statements and proof the item added (`provable
    check --steps` and `--mm0`, the guide's Feedback).
- **Browse** lists every definition the file sees (`apps/web/library.js`):
  - **The groups.** The file's own (with their markers), Base's
    (`src/lib/base.provable`), and the built-in types, constructors,
    operators and forms.
  - **Search and filter.** A search box matches names, signatures and doc
    comments (the comment lines just above a form), and chips filter by
    kind.
  - **An opened entry** shows its signature, its doc, the theorems that
    rewrite its calls (or a type's constructors), and, for the file's own,
    "Go to line N".
  - **From the code.** F12, or Ctrl/Cmd-click on a name, goes to the
    name's definition in the file, or opens it here. Hovering a name shows
    its signature, where it is defined, its doc and, for a def, the
    theorems about it. Completion (as you type, or Ctrl-Space) offers every
    name the file sees, its own first, with the forms and hint keys.
- **Console** runs queries on the current text and keeps them, with their
  answers, above the input (and across reloads):
  - **Modes.** An expression runs in the chosen mode: `eval` by default, or
    `test`, `simp`, `rules`. So `(rev (list 1 2 3))` is
    `(eval (rev (list 1 2 3)))`. A query written out runs as written.
  - **Answers.** A test shows passed, or its counterexample as a table.
    `simp` and `rules` answers name their rules as links into Browse. An
    error underlines the expression it is about in the query as typed.
  - **Keys.** Enter runs a complete query; in an open list it is a new
    line. ↑ and ↓ walk the history. In the code, Ctrl/Cmd-E runs the
    selection (or the list around the cursor).

**Accessibility.** Every row, entry and link is a button, so the keyboard
reaches it; the tabs follow the ARIA tab pattern (one Tab stop, the arrows
move); Esc leaves an item for its row. A screen reader hears each finished
check ("Checked: 3 of 5 theorems proved, 2 problems. Verified by mm0-c."),
the problem F8 moves to, and an error the cursor rests on. Text is at least
4.5:1 against its ground and controls' edges 3:1, in light and dark; the
pulse of a marker being checked stops under reduced motion.

The check is incremental (ADR 0005). After an edit, the worker keeps the
work for every top-level form above the first changed one and checks the
rest one form at a time. Comments and layout do not count as changes. mm0-c
still checks the whole proof at the end.

**Lessons.** `apps/web/lessons.html` (linked as "Lessons" from the editor's
header) runs the typed lessons, `docs/lessons/typed/*.md`, on the same wasm
`provable`: a map of the six lessons, then each lesson one level at a time,
with an outline of its sections on the left (the current one open on its
levels, a ✓ on each one done), the Markdown text, and a side panel of the
theorems and definitions so far. It shares the editor's palette and status
markers. Run and exercise cells are
editable CodeMirror editors with the editor's gutter markers, `:at`
underlines and hovers (`apps/web/marks.js`, shared with the editor); an exercise
has "Check", "Hint" and "Show answer", a prediction is compared with the
value, as on the untyped lessons page of nqthm-repl, its predecessor. Clicking a marker opens a
proved item's steps and MM0, or a failed theorem's suggestions. The cells
run in order, by the rules the lesson checker uses
(`apps/web/lesson-session.js`, shared with `test/lessons.mjs`): a cell is
checked in the file of the session before it (the accepted events of the
earlier cells, the reader's code where they ran their own) followed by its
own events. One worker keeps one incremental checker, so a check redoes only
the cell; what the earlier levels contribute is taken from the lesson where
the gate's checker settles it, and checked level by level after a reader's
own code.

**Deploying.** `apps/web/` is the whole site. `apps/web/build.sh` builds `provable.wasm`
and copies in what the pages need from outside it (mm0-c's wasm build, the
lessons, two examples from `test/bench/`, the CodeMirror bundle); then publish
`apps/web/` as it is on any static host. The editor is its `index.html`, the
lessons its `lessons.html`.

```sh
apps/web/build.sh                # apps/web/provable.wasm, apps/web/vendor/, and apps/web/wasm/, lessons/, two examples copied in
node apps/web/serve.js 8000      # http://127.0.0.1:8000/ (apps/web/, as a static host serves it)
node apps/web/cli.mjs FILE       # the wasm build in Node, like provable check FILE --verdict
node apps/web/incremental-test.mjs   # resumed checks against fresh ones, after edits
node apps/web/suggest-test.mjs URL    # accepting suggestions on the page (headless Chromium)
node apps/web/steps-test.mjs URL      # proof steps and MM0 on the page, after incremental checks too
node apps/web/lessons-test.mjs URL    # the lessons page: each lesson loads, cells and exercises check
```

The wasm build prints what the CLI prints. It runs about 1.5 times slower:
compiler pass 01 (`test/bench/compiler/`) takes 6 s to prove, and mm0-c checks
its 96 MB proof in 0.4 s. After an edit to its last theorem, the re-check
takes 0.1 s. The editor checks one file, so `import` is not available there.

## Tests and benchmarks

```sh
test/waterfall-gate.sh          # the gate: cargo test, spec suite, typed lessons, benchmarks (a few minutes)
test/waterfall-gate.sh --quick  # cargo test, spec suite, typed lessons
test/waterfall-gate.sh --bless  # also rewrite the benchmark baselines when more proves
```

- `test/spec/` holds one case per feature of the guide, run with
  `PROVABLE=src/provable/target/release/provable node test/spec.mjs`.
- The benchmarks are a ratchet: a theorem listed `proven` in
  `test/bench/baseline/*.tsv` may not stop proving, and mm0-c must accept every
  proof. A baseline that is just `all` means every theorem in that benchmark
  must prove, including ones added later; `--bless` writes `all` once a
  benchmark proves everything.
- No benchmark uses hints but the compiler pass (one, ACL2's). Results at the time of writing:

| Benchmark (`test/bench/`) | Proven |
| --- | --- |
| IsaPlanner, each property alone | 80 of 86 |
| IsaPlanner, in one file, earlier theorems as rules | 80 of 86 |
| ACL2's generalization cases (`generalize/`: rev-rev and others) | 5 of 5 |
| AVL store type lemmas (`store/types.provable`) | 13 of 13 |
| Agents' IsaPlanner lemma files (`isaplanner/lemmas/A`, `B`) | 20 of 22, 8 of 10 |
| A compiler pass over a mutual expression family (`compiler/01-remove-one-armed-if.provable`, one `:expand` hint) | 25 of 25 |

`docs/lessons/typed/` has the ACL2 tutorial lessons in Provable Lisp, and a sixth
on proving a compiler correct, checked by `node test/lessons.mjs`
(and run in the browser by `apps/web/lessons.html`).

**Store trial** (`docs/trials/2026-11-28-store-defthm/`): a fresh agent with
only the guide and the binary wrote and proved an AVL store against 12
required theorems.

| | Proven | Gate runs | Time |
| --- | --- | --- | --- |
| Provable Lisp | 12 of 12 | 1 | 18 minutes |
| ACL2 | 12 of 12 | 1 | 12 minutes |

## Layout

- `src/`: what runs and what is trusted.
  - `src/provable/`, the `provable` command (a Rust crate); its `src/`:
    - front end and tools: `syntax`, `types`, `elab`, `eval`, `testing`,
      `gate`, `ask`, `audit`, `advise`, `require`, `web` (the browser
      build's exports);
    - kernel and its MM0 encoding: `kernel`, `verify`, `logic`, `proofs`;
    - prover: `prover` (the simplifier), `waterfall` (the driver, goal names,
      checkpoints, hints on cases), `rules`, `hints`, `induct`, `lossy`
      (destructor elimination, fertilize, generalize, irrelevance, the tester
      gate), `typing` (type lemmas from the typing derivation), `linear`,
      `report`.
  - `src/theories/acl2.mm0`, `.mm1`: the base logic, Kaufmann and Moore's
    ACL2 logic. With `mm0-c` (from mm0, see Building), these are all that is
    trusted.
  - `src/lib/base.provable`: Base, the library every file sees.
- `apps/`: front ends. `apps/web/` (the editor and the lessons page) and
  `apps/editors/` (the Zed extension and the tree-sitter grammar).
- `docs/`: `language.md` (the guide), `guides/` (Base's libraries),
  `lessons/`, `notes/` (research notes), and the project's records:
  - `docs/adr/`: decisions.
    - 0001: the proof core.
    - 0002: the Rust rewrite.
    - 0003: the committed waterfall.
    - 0004: mutual recursion (a flag function, flag induction).
    - 0005: incremental checking in the editor (form hashes, marks, rollback).
    - 0006 (in progress): known prover gaps, and the decisions pending on
      lambda capture (the trusted base) and string operations.
    - 0007: the language server.
    - 0008: extraction.
    - 0009: fields by name (`get`, `change`, keyword patterns).
  - `docs/plans/`: work plans, with what was done and what is open.
  - `docs/trials/`: agent trials against ACL2.
- `test/`: the spec cases, the gate, and `test/bench/` (benchmarks).
- `examples/`: programs written in Provable Lisp (Advent of Code 2026).
- `src/provable/PORT.md`: the log of the Rust port.

## Building

Provable Lisp uses [Metamath Zero](https://github.com/digama0/mm0) as a
dependency, pinned to one revision in three places that change together:
`src/provable/Cargo.toml` (the `mm0b_parser` and `mm0_util` crates),
`flake.nix` (the `mm0` input) and `build.sh` (`MM0_REV`).

`build.sh` rebuilds `src/theories/acl2.mmb`, the compiled ACL2 base theory
`provable` checks against, and mm0-c's wasm build (`apps/web/wasm/`). Both are
gitignored, so run it in a fresh checkout. It takes mm0's source from
`MM0_SRC` (`nix develop` sets it), or else fetches the pinned revision
into `.deps/mm0`; it uses `mm0-rs` from `MM0RS` or the PATH, or else builds it
from that source; the wasm step needs `emcc` (in `nix develop`). Building
`provable` needs the same mm0 source for mm0-c, so run `build.sh` first.

```sh
nix develop          # rust (with wasm32), node, emcc, mm0-rs, MM0_SRC
./build.sh           # src/theories/acl2.mmb, apps/web/wasm/
(cd src/provable && cargo build --release)
apps/web/build.sh    # the site
test/waterfall-gate.sh
```

## License

MIT (`LICENSE.txt`). Third-party and CC0-derived parts are listed in `NOTICE.md`.
