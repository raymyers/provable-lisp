# cannon-lisp

Canon: a typed Lisp whose programs and theorems are checked, with an
ACL2-style automatic prover and Metamath Zero (`mm0-c`) as the final judge.
Every proof the prover finds is emitted as an MM0 proof and re-checked by
`mm0-c`; nothing in the prover is trusted.

```lisp
(defun app ((xs (List A)) (ys (List A))) (List A)
  (match xs (nil ys) ((cons h t) (cons h (app t ys)))))

(defun rev ((xs (List A))) (List A)
  (match xs (nil nil) ((cons h t) (app (rev t) (list h)))))

(defthm rev-rev ((xs (List A)))
  (= (rev (rev xs)) xs))
```

```
$ canon check rev.canon --verdict
(gate rev.canon (proven rev-rev) PROVEN)
(verdict rev.canon PROVEN)
```

`rev-rev` needs no helper lemma: the prover inducts, eliminates destructors,
fertilizes with the induction hypothesis, generalizes and inducts again, as
ACL2 does.

The language is described in the guide, `cannon-lisp-core.md`.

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

Build: `cd rust && cargo build --release` (`rust/toolchain.sh` puts cargo on
the path). The binary is `rust/target/release/canon`.

| Command | |
| --- | --- |
| `canon check FILE [--verdict] [--only NAME,..] [-o CERT]` | test and prove every item; `--verdict` re-checks the proofs with mm0-c |
| `canon check FILE --steps [NAME,..]`, `--mm0 NAME` | also print how each proved theorem was proved, or the MM0 an item added |
| `canon check FILE --require REQUIRED.canon` | a trial checker: FILE proves each required theorem with exactly its statement |
| `canon advise FILE NAME` | proposes lemmas and hints for a failed theorem, and prints only those it has verified |
| `canon ask FILE 'QUERY'` | `(eval ..)`, `(test ..)`, `(simp ..)`, `(rules f)` |
| `canon audit FILE` | how strong the theorems are: mutation survivors, vacuous hypotheses, uncovered defs |
| `canon run FILE`, `canon explain CODE`, `canon guide TOPIC` | run `main`, explain an error code, print a subguide |

## The editor

`web/` is a CodeMirror editor that runs `canon` in the browser. It is built
for `wasm32-unknown-unknown` (`rust/src/web.rs`; 2.5 MB, 0.8 MB gzipped). The
proof is then re-checked by mm0-c's own wasm build. Each item gets a gutter
marker, and hovering it shows what `canon check` printed about it. Beside
the code is a panel with three tabs, one shown at a time (Alt-1, Alt-2,
Alt-3; Alt-0 or ⟩ hides it; its edge drags to resize it):

- **Problems** lists every item with its marker and, in one line, why it
  failed: "false: xs = (list 0), ys = (list 1)", "stuck at Subgoal *1/1': ..",
  "E002 · unknown function lenn". The tab counts the problems, and "All" /
  "Problems" filters the list. Clicking an item's row or its marker opens
  the item's inspector (`web/report.js`):
  - **Cards.** What canon printed about the item is shown as cards: a
    checkpoint's `:where`, hypotheses, goal and blocked calls; a
    counterexample as a table; an error's code (hover it for `canon
    explain`) and a link to its place in the code. Each card keeps the line
    as printed, one click away. The raw `canon check` output is at the foot
    of the tab.
  - **A failed theorem's suggestions.** "Add lemma" puts the suggested
    `defthm` before the theorem, and "Add hint" adds the hint to its
    `:hints`, merged with an entry for the same goal. Opening the item also
    checks the suggestions, in a second worker: each lemma is proved, then
    the theorem with it (`canon check --suggest full`). The panel shows the
    progress, then ranks the suggestions and says what each did: "proves,
    and makes add-comm prove". Until then a lemma shows how many tests it
    passed. A hint is shown only once it is checked to make the theorem
    prove. The main check and mm0-c never wait for this, and an edit cancels
    it. Each edit is one undo step, and is checked like any edit.
  - **A proved item's details.** "Steps" shows how the waterfall proved a
    theorem, and "MM0" the statements and proof the item added (`canon
    check --steps` and `--mm0`, the guide's Feedback).
- **Browse** lists every definition the file sees (`web/library.js`):
  - **The groups.** The file's own (with their markers), Base's
    (`src/canon/base.canon`), and the built-in types, constructors,
    operators and forms.
  - **Search and filter.** A search box matches names, signatures and doc
    comments (the comment lines just above a form), and chips filter by
    kind.
  - **An opened entry** shows its signature, its doc and the theorems that
    rewrite its calls. It has buttons to go to it in the code, try it in
    the Console or list its rules there, and insert its name.
  - **From the code.** F12, or Ctrl/Cmd-click on a name, goes to the
    name's definition in the file, or opens it here.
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

The check is incremental (ADR 0005). After an edit, the worker keeps the
work for every top-level form above the first changed one and checks the
rest one form at a time. Comments and layout do not count as changes. mm0-c
still checks the whole proof at the end.

**Lessons.** `web/lessons.html` (linked as "Lessons" from the editor's
header) runs the typed lessons, `lessons/typed/*.md`, on the same wasm
`canon`: a map of the six lessons, then each lesson one level at a time,
with its sections and levels in the header, the Markdown text, and a side
panel of the theorems and definitions so far. Run and exercise cells are
editable CodeMirror editors with the editor's gutter markers, `:at`
underlines and hovers (`web/marks.js`, shared with the editor); an exercise
has "Check", "Hint" and "Show answer", a prediction is compared with the
value, as on the untyped page in `../nqthm-repl`. Clicking a marker opens a
proved item's steps and MM0, or a failed theorem's suggestions. The cells
run in order, by the rules the lesson checker uses
(`src/lesson-session.js`, shared with `test/lessons.mjs --typed`): a cell is
checked in the file of the session before it (the accepted events of the
earlier cells, the reader's code where they ran their own) followed by its
own events. One worker keeps one incremental checker, so a check redoes only
the cell; what the earlier levels contribute is taken from the lesson where
the gate's checker settles it, and checked level by level after a reader's
own code.

```sh
web/build.sh                # web/canon.wasm, and web/vendor/ from ../nqthm-repl
node web/serve.js 8000      # http://127.0.0.1:8000/web/
node web/cli.mjs FILE       # the wasm build in Node, like canon check FILE --verdict
node web/incremental-test.mjs   # resumed checks against fresh ones, after edits
node web/suggest-test.mjs URL    # accepting suggestions on the page (headless Chromium)
node web/steps-test.mjs URL      # proof steps and MM0 on the page, after incremental checks too
node web/lessons-test.mjs URL    # the lessons page: each lesson loads, cells and exercises check
```

The wasm build prints what the CLI prints. It runs about 1.5 times slower:
compiler pass 01 (`bench/compiler/`) takes 6 s to prove, and mm0-c checks
its 96 MB proof in 0.4 s. After an edit to its last theorem, the re-check
takes 0.1 s. The editor checks one file, so `import` is not available there.

## Tests and benchmarks

```sh
test/waterfall-gate.sh          # the gate: cargo test, spec suite, typed lessons, benchmarks (a few minutes)
test/waterfall-gate.sh --quick  # cargo test, spec suite, typed lessons
test/waterfall-gate.sh --bless  # also rewrite the benchmark baselines when more proves
```

- `test/spec/` holds one case per feature of the guide, run with
  `CANON=rust/target/release/canon node test/spec.mjs`.
- The benchmarks are a ratchet: a theorem listed `proven` in
  `bench/baseline/*.tsv` may not stop proving, and mm0-c must accept every
  proof. A baseline that is just `all` means every theorem in that benchmark
  must prove, including ones added later; `--bless` writes `all` once a
  benchmark proves everything.
- No benchmark uses hints but the compiler pass (one, ACL2's). Results at the time of writing:

| Benchmark (`bench/`) | Proven |
| --- | --- |
| IsaPlanner, each property alone | 80 of 86 |
| IsaPlanner, in one file, earlier theorems as rules | 80 of 86 |
| ACL2's generalization cases (`generalize/`: rev-rev and others) | 5 of 5 |
| AVL store type lemmas (`store/types.canon`) | 13 of 13 |
| Agents' IsaPlanner lemma files (`isaplanner/lemmas/A`, `B`) | 20 of 22, 8 of 10 |
| A compiler pass over a mutual expression family (`compiler/01-remove-one-armed-if.canon`, one `:expand` hint) | 25 of 25 |

`lessons/typed/` has the ACL2 tutorial lessons in typed Canon, and a sixth
on proving a compiler correct, checked by `node test/lessons.mjs --typed`
(and run in the browser by `web/lessons.html`).

**Store trial** (`docs/trials/2026-11-28-store-defthm/`): a fresh agent with
only the guide and the binary wrote and proved an AVL store against 12
required theorems.

| | Proven | Gate runs | Time |
| --- | --- | --- | --- |
| Canon | 12 of 12 | 1 | 18 minutes |
| ACL2 | 12 of 12 | 1 | 12 minutes |

## Layout

- `rust/src/`, the `canon` command:
  - front end and tools: `syntax`, `types`, `elab`, `eval`, `testing`,
    `gate`, `ask`, `audit`, `advise`, `require`, `web` (the browser
    build's exports);
  - kernel and its MM0 encoding: `kernel`, `verify`, `logic`, `proofs`;
  - prover: `prover` (the simplifier), `waterfall` (the driver, goal names,
    checkpoints, hints on cases), `rules`, `hints`, `induct`, `lossy`
    (destructor elimination, fertilize, generalize, irrelevance, the tester
    gate), `typing` (type lemmas from the typing derivation), `linear`,
    `report`.
- `theories/acl2.mm0`, `.mm1`: the base logic, Kaufmann and Moore's ACL2
  logic. With `mm0-c` (`../mm0-c`), these are all that is trusted.
- `docs/adr/`: decisions.
  - 0001: the proof core.
  - 0002: the Rust rewrite.
  - 0003: the committed waterfall.
  - 0004: mutual recursion (a flag function, flag induction).
  - 0005: incremental checking in the editor (form hashes, marks, rollback).
  - 0006 (in progress): known prover gaps, and the decisions pending on
    lambda capture (the trusted base) and string operations.
- `docs/plans/0003-waterfall-plan.md`: the work plan for 0003, with what
  was done and what is open.
- `docs/trials/`: agent trials against ACL2.
- `rust/PORT.md`: the log of the Rust port.

## The older JavaScript implementation

`src/` is the JavaScript prover this directory started from: a copy of
`../nqthm-repl`, an untyped ACL2/Nqthm-syntax REPL checked by mm0-c through
WebAssembly. `build.sh` rebuilds its assets (`acl2.mmb`, `nqthm.mmb`,
`wasm/`).

The Rust `canon` needs `acl2.mmb` too: it is a build input, gitignored, so
run `build.sh` (or copy it) in a fresh checkout.

The untyped lessons (`lessons/*.md`, `node test/lessons.mjs`) and the
transcripts (`test/transcripts/`, `node test/transcript.mjs`) still run on
it, outside the gate; the current lessons are the typed ones. It is no longer developed. Its documentation is in `../nqthm-repl`.
