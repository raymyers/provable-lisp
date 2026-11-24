# acl2-imp-compiler.lsp: status and open challenges

Written 2026-11-21 as a handoff for another look. Branch `nqthm`.

## The goal

`test/transcripts/acl2-imp-compiler.lsp` is a verified compiler from IMP
(skip, assign, seq, if, while over +, <, not, and) to a stack machine with
relative jumps, Concrete Semantics ch. 8 style. The REPL should behave roughly
like real ACL2 ("reasonable expectations of what would happen in ACL2"), and
every event must be re-checked by `mm0-c`.

- Source semantics: `ceval` is big-step with fuel and gives `:timeout`.
- Machine: `run p k c` with clock functions `aclk`/`bclk`/`ccount`.
- Main theorems: `acomp-correct`, `bcomp-correct`, `ccomp-correct`, and
  `compiler-correct`.

## Current state

- **Real ACL2 8.6:** the same file (`notes/imp-real-acl2.lisp`, with no
  expectation comments) passes all events, in about 4 s in total.
  - Hints it needs: `:induct` for acomp/bcomp/ccomp-correct and
    code-at-app-self, and `:use` for code-at-self.
  - It also needs `cfg` and `mstep` disabled.
  - Runner: `notes/debug-scripts/run.sh <file>`. It needs the books copy and
    env overrides described in that script.
- **REPL:** all 48 expectations pass, and `mm0-c` accepts the session after
  every event: `node test/transcript.mjs test/transcripts/acl2-imp-compiler.lsp`.
  The events are now identical to the real-ACL2 file: `(in-theory (disable
  fetch))` is no longer needed by the REPL, and ACL2 passes without it too,
  so it was removed from both.
- **Rest of the suite:** all 13 transcripts pass with the fixes below, with
  only the 3 known xfails (about 24 s in total).

## Fixed 2026-11-21 (in src/prover.js)

1. **The `saturate` depth cutoff.**
   - Problem: `saturate` stopped at depth 6, so a 7-conjunct `and` chain of
     hypotheses never got its last conjuncts into the context. Those were the
     `fetch` facts for the final `add`/`less` instructions.
   - Effect: the simplifier then case-split on every possible opcode, with 26k
     contexts. `bcomp-correct` took 40 s and produced a 3 MB proof.
   - Fix: splitting an `(if a b nil)` into its conjuncts no longer counts
     toward the depth. Now `bcomp-correct` takes 1.1 s and its proof is 0.2 MB.
2. **Ground evaluation in one giant theorem.**
   - Problem: `(run (ccomp *sum-prog*) ...)` produced a single 2.9 MB theorem.
     `mm0-c` failed it with "heap overflow": its proof heap is fixed at 65536
     entries (`mm0-c/verifier_types.c:28`). The error dump (huge expressions)
     then OOMed the in-process wasm runner. That was the "wasm OOM" seen
     earlier, not a memory leak.
   - Fix: during `evaluate`, each opened recursive call on constant arguments
     whose value is a constant becomes its own local lemma `GROUND_k`
     (`simp1`, the `groundLemmas` hook). The largest statement is now 0.27 MB.
     The cost is that this evaluation went from 0.7 s to 3.2 s, mostly
     encoding each lemma's statement, which contains the whole constant
     program again.

3. **Induction hypotheses as goal hypotheses, first** (later the same day).
   - At an induction leaf, `(IMPLIES ih1 (IMPLIES ih2 goal))` is now tried
     before plain simplification in the context holding the IHs as facts
     (`NQTHM_IHLAST=1` restores the old order).
   - `ccomp-correct`: 41 s to 2.5 s. The IMP transcript: 58 s to 10 s. The
     whole suite: 69 s to 24 s, same results (3 known xfails).

The profiling code is now behind `NQTHM_PROF=1` (module-level `prof`
counters, per-leaf stage timings). The `SPLITFIRST` experiment is removed.

## Open challenges

### 1. Plain simplification with IHs as facts explodes (worked around)

The earlier reading of the profile here was wrong about which stage was slow.
Measured with the stage timers: in the **while** case of `ccomp-correct`,
plain `proveBySimp` (IHs as context facts) ran for 43 s and **failed**,
returning the goal unsimplified; `ihAsHyps` then succeeded in about 1 s.
Trying `ihAsHyps` first sidesteps it, but the explosion is still there for
any goal that reaches the plain path:
- 3.7M `simp1` calls and 103k `assume`s, on a handful of atoms split
  thousands of times each: `(EQUAL (CEVAL body S (+ N -1)) :TIMEOUT)` (21k),
  `(EQUAL (CEVAL C (CEVAL body ..) (+ N -1)) :TIMEOUT)` (14k), the `fetch`
  of the back-jump (8k), `(CODE-AT P O (CCOMP C))` (2k).
- Each split is made locally, wherever the atom turns up as an IF test inside
  the goal, so the same atom is re-split in every sibling context. ACL2 would
  split once at the clause level.

Ideas, still open:
- Lift a split on an atom that recurs to the top of the goal (one case split,
  two contexts), rather than re-splitting at every occurrence.
- Share simplification results across sibling contexts. The simp cache is per
  `Context`, so each new branch re-simplifies the whole goal, including
  subterms that don't mention the split atom.
- Fail fast: a 43 s search that ends by returning the goal unchanged should be
  cut off by a budget on `assume`s, not only on function openings.

### 2. Ground-evaluation lemma cost

Each `GROUND_k` lemma's statement repeats the full constant program. Numerals
are unary `(BINARY_PLUS ONE ...)` chains, which makes this worse. Options:
- only make lemmas for calls whose sub-proof is large (count proof nodes, or
  start a lemma when the size crosses a threshold);
- or abstract the program constant with a `def`.

Also, `isConst` excludes CONS and nullary terms on purpose, so the hook uses
`constStr` on every argument. It isn't memoized and could be.

### 3. Other open items

- Hints: `:in-theory`, `:expand` and `:do-not-induct` are in
  (`acl2-hints.lsp`), and failures print clause-style checkpoints. Still
  missing: `:cases`, `:expand` with `:free`, subgoal hints, and rule classes
  other than `:rewrite`.
- A second example, `acl2-fold.lsp` (constant folding; real-ACL2 copy in
  `notes/fold-real-acl2.lisp`), found two gaps, now fixed: user theorems
  `(integerp (f ..))` / `(booleanp (f ..))` were not used as type
  prescriptions, so goals such as `(acl2-numberp (lookup x s))` were left
  and the prover fell into pointless inductions (4 to 13 s, and a proof big
  enough to exhaust memory in the checker run). Writing the next example
  the way one would for ACL2, and comparing checkpoints with
  `:do-not-induct t`, is the quickest way to find such gaps.
- Where the REPL is still unlike ACL2 on that file: it opens the evaluator
  on a constructor term without the `:expand` hints ACL2 needs, and it
  proves the smart-constructor lemmas without the fixing lemmas by
  inducting. Both make it more permissive, not less.
- The base-theory library sources were only in the scratchpad. They are now
  copied to `notes/acl2-lib-src/`.
  - Build:
    `cat lib1a disj lib1b lib2 num1 num2 num3 num4 lt linear int (.mm1) > lib.mm1 && EXTRA=lib.mm1 ./build.sh`.
    `build.sh` has hard-coded scratchpad paths and needs `mm0-rs` and `mm0-c`
    built there.
  - Then copy `acl2.mm1` to `examples/acl2.mm1`, and in nqthm-repl run
    `MM0RS=... sh build.sh`.
  - These should probably move somewhere permanent in the repo.
- The 4 axioms added to `examples/acl2.mm0` are not in the Kaufmann–Moore
  paper, and are marked so: INTEGERP_PLUS, INTEGERP_STAR, INTEGERP_MINUS and
  INTEGERP_discrete. The user approved them.

## Debug tooling (`notes/debug-scripts/`)

Node lives at `/nix/store/vxh4ylwcdwyqhils1q6084ih7l5qinwk-nodejs-24.22.2/bin/node`.

| Script | What it does |
| --- | --- |
| `run.mjs FILE` | Runs the events with timings. `W=` sets the output width; add `NQTHM_PROF=1` for per-leaf stage timings and counters. |
| `proofsize.mjs FILE` / `bigthms.mjs FILE` | Proof size per event / per statement (`MIN=` sets the threshold in bytes). |
| `memchk.mjs FILE` | Heap use per event. `CHECK=1` runs the wasm `mm0-c` after each event; `ONLY=prefix` checks one event. |
| `dumpat.mjs FILE OUT` | With `ONLY=prefix`, writes `OUT.mmb` and `OUT.mm0` at that event, for native `mm0-c OUT.mmb < OUT.mm0`. |
| `patch.mjs FILE PATCH` | Exact-text block replacement (`<<<<` / `====` / `>>>>`). An empty replacement breaks it. |
| `run.sh` | Runs real ACL2 on a file. |

`NQTHM_DEBUG=1` prints the leaf facts and failed subgoals.
