# Implementation plan: the committed waterfall (ADR 0003)

- Decision record: `docs/adr/0003-committed-waterfall.md`. This file is the work plan for it.
- Written 2026-11-28, after a derisking pass that left a working spike on the branch (M0 below).
- Audience: the agents implementing it (mostly Opus), several at a time.

Tick a box in the same commit that makes its "done when" true. If a task turns out wrong or unnecessary, strike it through and say why in one line; do not delete it.

## 0. Start here: the order of work

A session picking this up needs only this file, the ADR and the repository. Read sections 1 to 3 once, then take a task as follows.

**Before any task:** section 2.3 lists three amendments to the ADR that this plan assumes. Until the ADR's author has accepted or rejected them (recorded in the box below), work may proceed on M1.1, M2.1, P1 and H1, which do not depend on the answer. M1 is not ticked as done until the box is.

- [ ] Amendments of 2.3 decided (write the decision next to each one there).

**The order:**

| Step | Tasks | How |
| --- | --- | --- |
| 1 | M1.1; alongside it M2.1, P1, H1 | M1.1 is one agent, and nothing else touches `proof.rs`, `prover.rs` or `elab.rs` until it is merged: it moves the spike out and fixes the clause and process types the other tracks use. Reviewed before step 2 starts. M2.1, P1 and H1 work in other files and can run at the same time. |
| 2 | M1.2, M1.3, M1.4 | In parallel, one agent and one worktree each. M2.1 is reviewed before M2.2 starts. |
| 3 | M1.5, M1.6, then M1.7; M2.2 to M2.4 alongside | M1.5 needs M1.2 and M1.4; M1.6 needs M1.2 and M1.3. M1.7 closes M1. |
| 4 | M3.1, reviewed; then M3.2 to M3.6 | M3.5 in parallel with M3.2 to M3.4. M3.3 waits for M2.4 if M2 is still open (it removes the second lazy pass). |
| 5 | M4.1 to M4.3, and L0, reviewed | M4 and L0 in parallel. |
| 6 | M5.1 to M5.4 in parallel; M6.1 to M6.4 in order | M5 needs L0; M6 needs M4. |
| 7 | M7.1 to M7.3 | After everything else. P2 (the guide) is written along the way, a section with each milestone. |

**Picking a task:** take the first unticked task of the earliest step whose prerequisites are ticked and that nobody has claimed. Claim it by adding `(in progress, branch NAME)` after its title in a commit of its own on `waterfall`, so parallel sessions see it.

**Doing a task:**

1. Branch off `waterfall` in a worktree of your own.
2. Write the task's test first, as a `;; todo` spec case or a failing `cargo test`.
3. Implement, running `test/waterfall-gate.sh --quick` as you go.
4. Check that the test discriminates (rule 4), then run the full gate; `--bless` if more proves.
5. One commit: the change, its test, the new baselines, the box ticked, and any number the task asks to be recorded here.
6. Rebase onto `waterfall`, run the full gate again if anything under `rust/src` moved, and merge.

**Review:** a task marked [design] stops after step 5, on its branch. The reviewer (the session coordinating the work, or the ADR's author) reads the interface it fixes against section 3 and merges it or sends it back. Nothing builds on a [design] task before it is merged.

**When a task does not go as written:** a test that cannot be made to pass, a baseline theorem that has to be lost, a "done when" that turns out wrong. Stop, do not bless, and write what was found under the task (two or three lines, with the evidence). Then either split off the part that works as its own commit, or leave the box unticked and take another task. Changing a milestone's "done when" is the ADR author's decision.

## 1. Rules for every increment

1. **One task, one commit, on a branch off `waterfall`.** Parallel agents each work in their own git worktree and rebase onto `waterfall` before merging.
2. **The gate passes before every commit:**

   ```sh
   test/waterfall-gate.sh          # build, cargo test, spec suite, benchmarks vs baseline (about 3 minutes)
   test/waterfall-gate.sh --quick  # build, cargo test, spec suite (10 seconds), while iterating
   ```

   The benchmarks are a ratchet: a theorem listed `proven` in `bench/baseline/*.tsv` may not stop proving. When a task proves more, run `test/waterfall-gate.sh --bless` and commit the new baselines with it.
3. **Every task adds its own test.** A spec case in `test/spec/11-waterfall.canon` (or a new `12-…` file) for anything visible in `canon check` output; a `cargo test` for internals. Write the case first, with `;; todo`, so the runner forces the tick when it passes (see `test/spec/README.md`).
4. **Check that the test discriminates.** Turn the feature off (or revert the change) once and see the case fail. The cases already in `11-waterfall.canon` were checked this way.
5. **mm0-c is the judge.** A proof counts when `canon check --verdict` prints `SPEC-PROVEN`. A `(rejected …)` line is a soundness-relevant bug in proof construction: stop and fix it before anything else.
6. **The old proof layer keeps working until M7.** `defprop`/`defproof` and the 171 cases in `test/spec/01`–`10` are the regression baseline. Do not edit their expected output to make a waterfall change pass.
7. **Stay inside your task's files** (section 4 lists them per track). `prover.rs` is 4,800 lines and shared: when a task has to touch it, keep the edit small, and say so in the commit message so parallel tracks can rebase.
8. **Ask for review on the tasks marked [design]** before building on them. They fix an interface other tracks depend on.

## 2. What the derisking pass established

The spike is on the branch: `defthm` in `elab.rs`, `Session::waterfall` in `proof.rs`, `Prover::induction_candidates`, `changing` and `push_subgoal` in `prover.rs`. It is marked `SPIKE` in comments and steered by `CANON_WF_*` environment variables (table at the end of this section). Measurements are reproducible with `bench/defthm.sh`.

### 2.1 Numbers

| Measurement | Result |
| --- | --- |
| Baseline before the ADR: spec suite | 171 of 171 (the ADR says 161; 171 is the count on this branch) |
| Baseline: IsaPlanner by `bench/run.sh` | 73 of 86 (67 at tier 1, 6 at tier 2) |
| Bare `defthm`, each property alone (`bench/defthm.sh iso`) | **68 of 86**, mm0-c accepts all: the 67 of tier 1, plus p64 |
| Bare `defthm`, all in one file, earlier ones as rules (`cum`) | **70 of 86** (adds p51, p78), p04 marked `:rule-classes nil` |
| The 13 that need lemmas, lemmas as bare `defthm`s (`lemmas/A.canon`, `B.canon`) | **5 of 13** (p20, p52, p53, p73, p78) |
| Spec suite with the spike | 180 of 180 (9 new cases) |

### 2.2 Findings, each one a decision or a task below

1. **A committed induction choice costs nothing on this benchmark.** `bench/run.sh` tries up to eight inductions per property. The spike picks one, by ACL2's score (the fraction of the call's arguments that the recursion changes and that are variables; then how many; then position), and proves all 67 of tier 1. Without the score, taking the first candidate proves 61.
2. **The tester cannot gate the choice of induction.** ADR decision 5 lists it among the lossy steps the tester gates. For a true conjecture every scheme's cases are true, so testing them tells nothing. The choice is a heuristic (finding 1) plus the `:induct` hint; other schemes are the advisor's to search (M6). The tester gates generalization, fertilization and irrelevance only.
3. **Global rules work once two ACL2 behaviours are copied.**
   - *Non-recursive defs open before rules match.* `Prover::set_rules` "holds" every non-recursive def that appears in a rule's left side. With global rules that froze `max2` for every later proof (58 of 86). The spike clears `held`; ACL2 warns instead ("rule about a non-recursive function"), and the user disables the def.
   - *Permutative rules need a loop-stopper.* p23 `(= (max2 a b) (max2 b a))` as a rule loops (`:looped (p23)`). The spike leaves such rules out with a crude test that also drops associativity (p22, p31) and p12, p41; M1 replaces it with ACL2's term-order test.
   - With both, nothing regresses and three more prove.
4. **Misoriented theorems are the user's to mark, as in ACL2.** p04 `(= (+ 1 (count n xs)) (count n (cons n xs)))` fights the unfolding of `count` and blocks p38, p75, p76. p52 `(= (count n xs) (count n (rev xs)))` rewrites its own right side. Both loop or block in ACL2 too; `:rule-classes nil` is the answer, and the loop report (`:looped`) already names the rule.
5. **Pushing a stuck goal to a nested induction works in this code, with mm0-c's verdict.** `push_subgoal` turns the stuck goal and the context's facts into a lemma over fresh variables, proves it by simplification or the best induction, adds it as a theorem and instantiates it. `take-all`, `drop-all`, p64 and (in the cumulative run) p51 prove this way. This is the mechanism for "push", and for every lossy process: each produces a new clause, proved as a lemma of its own. No rollback is needed, because a pushed goal that fails fails the proof.
6. **The simplifier is prove-or-stuck, not a clause transformer.** `prove`, `prove_stuck` and `prove_split_on` split on `IF` tests recursively and return a proof or the innermost stuck goal with its context (`stuck_at`). A clause is therefore (the facts of a `Context`, a goal), and the waterfall's hook is the point where `prove` gives up. M3 builds on that rather than rewriting the simplifier to return clause sets (design note 3.2).
7. **Pushed clauses are noisy.** They carry every saturated fact, with duplicates and double negations (`(NOT (NOT (CONSP x)))`). Cleaning them is M3's preprocess and M5's irrelevance elimination, and it is needed before checkpoints are readable (M4).
8. **Failure got slower.** A failing proof now costs about 3 seconds (two lazy modes, pushes two deep, 100,000 steps each); a proving one is as fast as before. The whole benchmark went from 10 to 65 seconds. ADR reason 4 (fast failure) needs the budget task in M3.
9. **What the remaining 16 need** (cumulative run), by cause. Read from the stuck reports and the agents' hand proofs; a diagnosis, not a test:

   | Properties | What is missing | Where |
   | --- | --- | --- |
   | ~~p49, p60, p61, p63~~ | a case split on the tail inside an induction case (`(cases tail)` by hand before) | M3: destructuring a pushed clause; M5: destructor elimination. **p60 proves alone since M1.4** (the flaw test: `(last ys)` changes `ys`, which `(append xs ys)` holds fixed, so the induction is on `xs`); p60 and p61 in `cum` since M3.1. **All four proven by M5.1** (destructor elimination), in `iso` and `cum` |
   | ~~p58, p82~~ | induction that follows two recursions at once (`zip` with `take`/`drop`); `(drop n (cons x xt))` does not open because `drop` tests `n` first (seen in their stuck reports) | **proven by M1.4's merging** (`iso`, `cum`, `lemmas-B`): the merged scheme steps `n`, `xs`, `ys` together, so no `drop` of a cons is left to open |
   | ~~p57~~ | diagnosed in M1.4: needed the IH at `(- n 1) (- m 1) (cdr xs)`, i.e. `take m xs` and `drop n xs` merged (stuck before at `(drop (+ -1 n) (take (+ -1 m) tail)) = nil` under `m < n`) | **proven by M1.4's merging** |
   | p85 | diagnosed in M1.4: the merged scheme (`zip`, `rev`, `len` on `xs`, `ys`) is the right one; its cons case needs `zip-append-eq` at `(rev xt) (rev tail)`, whose hypothesis `(= (len (rev xt)) (len (rev tail)))` needs backchaining through `len-rev` (with `lemmas/B.canon` it is reported as exactly that near-miss) | R2 (backchaining); alone, the two lemmas (advisor, M6) |
   | p83, p84, ~~zip-append-eq~~ | a nested induction on a second list, in a clause that needs cleaning first | M3 (zip-append-eq proves in `lemmas-B` since M1.4's merging) |
   | p72, p74, rev-drop, rev-take | lemma instances that do not match as rewrite rules (agents cited them with arguments) | M1: `:use`; M5: generalization |
   | p20, p52, p53, p73 | prove with lemmas (file `lemmas/A.canon`); alone they need the lemma | advisor (M6) |

10. **Not derisked: type facts from the typing derivation (M2).** Only read, not spiked. It is the largest unknown left; M2 starts with its own spike and a benchmark item, as `notes/canon-prover-difficulties.md` item 5 asks.
11. **Not reproduced: the kernel crash** (`kernel.rs:1061`, index out of bounds, difficulties item 2). Task H1.

### 2.3 Amendments to the ADR these findings suggest

For the ADR's author to accept or reject; the plan below assumes them.

- **M1's "done when".** The ADR asks that all 13 lemma-dependent properties prove with bare lemmas at M1. Five do. The other eight need M3 and M5 machinery (finding 9). Proposed: M1 is done at the 67 plus those five; the eight are tracked in the table above and close as their milestone lands.
- **Decision 5** does not apply to the choice of induction (finding 2).
- **Decision 4, simplify: "Canon's unfolding rule".** It stays the default, but p58 and p82 show a case ACL2 opens and Canon does not. M3 decides between widening the rule and requiring `:expand`.

### 2.4 Spike switches

All are for measurement and go away as their task lands. `CANON_WF_DEBUG` stays: it is the debug trace (goal names from M3.2).

| Variable | Effect |
| --- | --- |
| `CANON_WF_DEBUG=1` | one line per theorem on stderr: `simplify`, `induct cand i of n: f`, `pushed and proved`, `pushed, not proved`; since M1.4 also `cands:` (each candidate with its merged calls, score, number of changed variables, `flawed`); since M1.3 also `NAME: rule` as each rule is added |
| ~~`CANON_WF_TRYALL=1`~~ | ~~try every induction candidate in order~~ removed in M1.7: the waterfall commits to the best candidate; trying others is the advisor's (M6.3) |
| ~~`CANON_WF_NOSCORE=1`~~ | ~~candidates in textual order~~ removed in M1.7 (the M1.4 test checks scoring, merging and flaws directly) |
| ~~`CANON_WF_NOPOOL=1`~~ | ~~no pushed subgoals~~ removed in M1.7 (`:do-not-induct`, M3.4, is the user's way to forbid nested induction) |
| ~~`CANON_WF_NORULES=1`~~ | ~~no global rules~~ removed in M1.7 (`in-theory`, M1.6, disables rules) |
| `CANON_WF_WALK=1` | since M2.2: type lemmas of non-recursive defs by the typing walk (`typing.rs`) instead of the search (since M2.3 also recursive defs, `infer_type`, and generic instances, `type_instance`); `=cmp` (or `=cmp:FILE`) does both and logs per def `name search walk same/DIFFERENT/SEARCH-ONLY/WALK-ONLY/neither` to stderr (or FILE) |
| ~~`CANON_WF_HOLD=1`~~ | ~~hold non-recursive defs in rule left sides (the old behaviour)~~ removed in M1.3: waterfall proofs never hold (`Prover::set_global_rules`); W002 warns instead, and `in-theory` (M1.6) disables |
| ~~`CANON_WF_PERM=1`~~ | ~~keep permutative rules (they loop)~~ removed in M1.3: permutative rules are kept, with the term-order loop-stopper |

## 3. Design notes

### 3.1 Module map

New code goes in new files so that parallel tracks do not collide. The spike's code moves out of `proof.rs` and `prover.rs` in M1.

| File | Holds | Track |
| --- | --- | --- |
| `rust/src/waterfall.rs` (new) | the driver: clause, goal names, process order, the pool, hint application, step counters | W |
| `rust/src/hints.rs` (new) | `defthm` options and hints parsed to data, `in-theory` and `deftheory` events, their errors | F |
| `rust/src/rules.rs` (new) | the rule base: classes, enabled set, index by head symbol, loop-stopper, warnings | R |
| `rust/src/induct.rs` (new) | candidates, flaws, score, merging, the `:induct` hint | I |
| `rust/src/typing.rs` (new) | type lemmas from the typing derivation | T |
| `rust/src/lossy.rs` (new) | destructor elimination, fertilize, generalize, irrelevance; the tester gate | L |
| `rust/src/advise.rs` (new) | the advisor | A |
| `rust/src/report.rs` | checkpoint reports (extended) | C |
| `rust/src/prover.rs` | the simplify process; shrinks as pieces move out | shared, small edits |
| `rust/src/proof.rs` | the `defproof` interpreter; deleted in M7 | frozen except M1.1 |

### 3.2 The clause and the hook  [design]

A **clause** is a list of literals (term, negated?) and a conclusion, in a kernel `Ctx`, with a proof obligation `G -> holds conclusion` where `G` proves every literal. In this code that is `(Context, E)`: `Context.facts` are the literals with their proofs, and the goal is an `E`.

A **process** takes a clause and returns one of:

- *miss*;
- *proved* (a `P` of `G -> holds goal`);
- *hit*: child clauses, and a function from the children's proofs to the parent's. For the lossy and pushing processes the child lives in a new `Ctx` as a lemma `holds (IMPLIES h1 (… g))`, and the function is "add it as a theorem, instantiate, discharge the hypotheses from the facts" (`push_subgoal` does exactly this today).

The simplify process is the existing `prove_leaf`/`prove_case`/`prove`. It does its case splits internally and calls back into the driver at each goal it cannot close (today: the line in `Prover::prove` that calls `push_subgoal`). The driver then runs the remaining processes on that clause and returns a proof or `None`. Because nothing is undone, the first `None` fails the theorem; `pool_dead` records that so enclosing splits do not retry.

Consequences to keep in mind:

- Children are proved depth-first at the point they arise, not collected in a pool and proved later. For a committed prover the result is the same, with one exception the driver handles itself: **abandon and induct on the original.** The top-level simplify pass runs with the hook off; if it fails, the driver inducts on the original goal (this is the spike's behaviour, and ACL2's when the goal was split before a push). With `:otf-flg`, the hook is on from the start.
- Goal names follow the path of splits and pushes. The simplifier's splits are nested binary `IF` splits, where ACL2 numbers the clauses of one simplification step `Subgoal n` … `Subgoal 1`. M3.2 flattens a pass's leaves into that numbering; exact agreement with ACL2 is only required on the list lessons (ADR M3).
- A lemma made from a clause must not contain binders (`lam`, `al`) in its literals; the spike declines to push such goals. Since M3.1 the theorem's interface laws are passed as hypotheses of the lemma.

### 3.3 Rules  [design]

- A rule is made from every proved `defthm` unless `:rule-classes nil`. M1 has `:rewrite` only (`prover::rule_of`: an equation rewrites left to right; any other conclusion proves that term). Rules whose left side does not bind every variable are rejected by `rule_of` today; with global rules that becomes ACL2's free-variable matching against the context's facts (R3), and until then a warning, not an error.
- The enabled set is per theorem: the global theory after the last `in-theory` event, adjusted by an `:in-theory` hint. A def's unfolding is a rule in that set too (`(disable f)` keeps `f` closed, which replaces `held`).
- Today cited rules are off while a rule's hypotheses are relieved (`relieving > 0`). That is `auto`'s "no chaining". Backchaining is turned on in R2 with ACL2's guards: a depth limit and a stack of the hypotheses being relieved, so that a rule does not relieve its own hypothesis.
- `self.rules` is scanned linearly at each term. R1 indexes by the head symbol of the left side.

### 3.4 Type facts (M2)  [design]

What exists: `Logic::type_hyp` gives the predicate of a type at a term (`p_List_Nat x`, or `(AND (INTEGERP x) (NOT (LT x ZERO)))` for `Nat`; nothing for a type variable). `Prover::infer_type`, `infer_nonrec_types` and `type_instance` prove `(IMPLIES (types of the arguments) (type of (f args)))` by running the prover, per instance of a generic def, and push the result to `type_rules`.

The replacement keeps the statement and the place the lemmas are stored, and changes how the proof is made:

- a recursive def: `induct_def` on the def's own call gives the case structure and the induction hypotheses at the recursive calls; each case is then closed by a walk over the typed `Expr` (`elab::ExprK`), one kernel step per form: variable (a hypothesis), constructor (the predicate's unfolding), `match` clause (fields typed from the scrutinee's predicate and the constructor test), `if`, `let`, a call (its type lemma, or the induction hypothesis), a primitive (a fixed lemma per operator);
- a non-recursive def: the same walk without the induction;
- a generic def: the walk is done per instance, on demand, as `type_instance` does now.

Risks to settle in T1 before writing the whole walk: `Nat` subtraction and division (their results' type facts), fields of polymorphic datatypes, defs admitted by a `:measure` (the induction is `induct_lex`), and interface methods (their types are hypotheses).

Settled by the M2.1 spike (`rust/src/typing.rs`; findings and the interface under M2.1): the walk works for all but interface methods and function parameters, which remain for M2.3.

### 3.5 The tester gate (M5)  [design]

`report::counterexample(prog, subject, goal, hyps)` already tests a stuck goal: it decodes kernel terms to Canon syntax (`report::Names`, `tree`, `decode`) and runs the tester. The gate reuses it: a lossy step's child clause is decoded and tested with a seed derived from the clause; falsified means the step is a miss and is recorded. A clause that cannot be decoded faithfully counts as "not tested", and the step is then taken only for generalization-free cases (decide in L0 which; the conservative answer is "a lossy step whose result cannot be tested is a miss").

Fixed in L0 (`rust/src/lossy.rs`):

- **Interface.** A process builds a `lossy::Child { cx, hyps, goal, types }` (terms of `cx`, each meaning `holds t`; `types` the Canon types of the variables it knows, as a generalization's fresh variable) with `Child::of_lemma(env, cx, stmt)` from the lemma form `(IMPLIES h1 (.. g))` that `push` builds, or `Child::of_clause(env, cx, ctx, goal)` from a context's facts, and calls `Prover::gate(&mut self, process: &str, child: &Child) -> GateResult`, one of `Passed { tested }`, `Falsified(Vec<(Sym, Sexp)>)` (Canon names and values) or `Untested(String)`. Only `Passed` lets the step be taken (`GateResult::passed`). `Prover::gate_test` is the same test without recording, and also returns the clause in Canon syntax.
- **The record.** Every miss is pushed to `Pool::gate.rejected` (`waterfall.rs`): `lossy::Rejected { process, clause, why }`, shown by `Rejected::sexp` as `(miss generalize :clause (= (rev ys) xs) :counterexample ((ys (list 0)) (xs nil)))` or `(miss P :clause C :untested "why")` (not `(rejected ..)`, which is mm0-c's verdict). M4 takes and prints them; nothing clears them yet.
- **Seed.** FNV-1a of the decoded clause's text with its variables renamed by position (`v0`, `v1`, ..): the same clause gives the same result in any run, at any point of the proof, under any names.
- **Types.** A variable without a given type takes it from a type literal of the clause (`(p_List_Nat x)`; `(INTEGERP x)`, as Nat with `(NOT (LT x 0))`; `(BOOLEANP x)`; `(STRINGP x)`).
- **Untested, decided: always a miss, for every gated process** (generalize, fertilize, irrelevance). The cases: a head with no exact Canon form (`CAR`, `CDR`, `ACL2_COUNT`, a nullary def: anything but the decoder's exact list and the defs); `CONSP` of anything but a variable of a nil/cons type; a dummy (binder); a function variable (sort `fun`); a variable with no type; a decoded clause that does not elaborate; the tester's own `untestable`, or an error. No case is taken untested: an untested child of generalize or fertilize is exactly where a wrong step would go unseen, and irrelevance only drops literals, so its child is untestable only where the parent is. Destructor elimination (M5.1) is an equivalence under the constructor test it eliminates on, and is not gated.
- Facts that are not `holds a` / `~ holds a` (induction hypotheses, laws) are left out by `of_clause`: the tested clause is weaker, so a counterexample may be spurious (a needless miss), never a wrong step taken.

## 4. Tracks and how they run in parallel

```
M0 done
 ├─ W  driver ───────── M1.1 ─ M1.5 ───── M3.1 ─ M3.2 ─ M3.3 ─ M3.4 ─┬─ M5 (4 tasks in parallel) ─┐
 ├─ F  front end ────── M1.2 ─ M1.6 ───── M3.5 ───────────────────────┤                           │
 ├─ R  rules ────────── M1.3 ─ R2 ─ R3 ───────────────────────────────┤                           ├─ M7
 ├─ I  induction ────── M1.4 ─ I2 ────────────────────────────────────┤                           │
 ├─ T  type facts ───── M2.1 ─ M2.2 ─ M2.3 ─ M2.4 ────────────────────┘                           │
 ├─ C  reports ──────────────────────────── M4.1 ─ M4.2 ─ M4.3 ──────── M6 (advisor) ─────────────┤
 └─ P  port and docs ── P1 ─ P2 (continuous) ──────────────────────────────────────────────────────┘
```

- Section 0 gives the order to take tasks in; this is the dependency picture behind it.
- **M1.1 lands first.** M1.2, M1.3 and M1.4 touch different files once it has moved the spike out of `proof.rs`. M2.1, P1 and H1 do not depend on it.
- **M3 needs M1.1.** **M4 needs M3.1 and M3.2.** **M5 needs M3.1 and L0**; its four processes are then independent. **M6 needs M4.** **M7 needs everything.**
- T (M2) is independent of all the others until M2.4 deletes the search in `prover.rs`.

## 5. Milestones

### M0. Tracer bullet (done, 2026-11-28)

- [x] `defthm` parses as a property with the marker proof step `(:waterfall option …)`; `:rule-classes nil` is read.
- [x] Driver: simplify with every proved rule; failing that, induct on the original goal by the best-scored candidate.
- [x] Pushed subgoals with nested induction, two deep, accepted by mm0-c.
- [x] `bench/defthm.sh` (`iso`, `cum`, `file`), `bench/isaplanner/lemmas/{A,B}.canon`, `bench/baseline/*.tsv`.
- [x] `test/waterfall-gate.sh`; `test/spec/11-waterfall.canon` (9 cases).

### M1. `defthm`, global rules, the driver, `:induct` and `:use`

Done when: `isaplanner-iso` ≥ 67 with every tier 1 property among them, `lemmas-A` and `lemmas-B` prove at least p20, p52, p53, p73, p78 (see 2.3 for the other eight), all with mm0-c's verdict; no `CANON_WF_*` switch is needed for the result; `defprop`/`defproof` cases still pass.

- [x] **M1.1 (W) [design] Move the spike into `waterfall.rs`.** `Session::waterfall`, `wf_attempt`, and `Prover::push_subgoal` become the driver with the clause and process types of 3.2 (processes: simplify, push, induct). `proof.rs` keeps only the call. No behaviour change. *Test:* the gate, unchanged baselines.
  Done 2026-11-28: `waterfall.rs` holds `Clause`, `Outcome`, `Process`, `Pool` (was `Prover::pool_*`), the driver (`Session::waterfall`, `wf_attempt`, `add_rule`) and the push process (`Prover::push`, called through `Prover::wf_hook` from `prove`). `induction_candidates` and `changing` stay in `prover.rs` for M1.4. Gate unchanged (68/70/18/3).
- [x] **M1.2 (F) `hints.rs`: parse `defthm` fully.** `(defthm name (params) body :hints ((goal-name hint …) …) :rule-classes X :otf-flg B)` into a `ThmSpec` stored on the program (replace the `(:waterfall …)` marker step). Unknown keys and hints are E020 errors naming the key; `:rule-classes` accepts `:rewrite`, `nil`, and a list. *Test:* spec cases for a good form, an unknown hint, a malformed `:hints`.
  Done 2026-11-28: `hints::ThmSpec` in `Program::thms`; `Session::waterfall` takes it. Parsed hints: `:induct :use :in-theory :expand :cases :do-not :do-not-induct`; until their task lands, a theorem with any hint is open with E016 naming it ("not implemented yet"), so no hint is silently ignored. `:otf-flg` is parsed and not yet acted on (M3.4). Spec cases `defthm-options-full-form`, `defthm-unknown-hint`, `defthm-unknown-option`, `defthm-malformed-hints`; `cargo test hints`.
- [x] **M1.3 (R) `rules.rs`: the rule base.** Global rules with an enabled set; index by head symbol; `rule_of` moves here. Remove `held` for waterfall proofs and emit ACL2's warning (W-code, new) when a rule's left side contains an enabled non-recursive def. Replace the spike's permutative test with the term-order loop-stopper (a permutative rule applies only when it makes the term smaller in a fixed total order). *Test:* commutativity and associativity of `max2` as rules in one file, with a theorem that needs both orders (p22–p25 in `cum` mode all proven, and p12, p22, p31, p41 are rules again); a case for the warning.
  Done 2026-11-28: `rules.rs` holds `Rule`, `rule_of`, `RuleBase` (global rules plus a `disabled` name set, empty until M1.6), `RuleSet` (a proof's rules indexed by head), `variant` (permutative = the sides are variants), `term_cmp` (variable occurrences, then function applications, then lexicographic) and `nonrec_defs_in_lhs`. `Prover::set_global_rules` sets a waterfall proof's rules without holding anything; W002 warns instead, for non-recursive defs *below* the head of the left side (Canon tries rules at a term before its def opens, so unlike ACL2 a def at the head does not block). Gate 68/70/18/3 before and after, spec 185 → 188 (on `waterfall` after M1.2, H1, P1). The gate's `to-defthm` check failed on `waterfall` then (its "with hints" output got E016 from M1.2 for every hint); fixed by M1.5. In `cum`, p22–p25 all prove, and p12, p22, p23 (permutative), p31, p41 are rules (`CANON_WF_DEBUG` prints `NAME: rule`). With max2 enabled, opening it decides every max2 goal, so no max2 theorem *needs* the rules: `defthm-permutative-rules-with-loop-stopper` checks that comm and assoc as rules do not loop (it fails with the loop-stopper off), and `defthm-permutative-rule-is-needed` uses a recursive `mx` whose comm rule is needed (it fails before M1.3).
- [x] **M1.4 (I) `induct.rs`: candidates.** Move `induction_candidates` and `changing`. Add ACL2's flaw test (a candidate whose changing variables are also held fixed by another call's controllers) and merging of candidates that change the same variables (the merged scheme has both case structures and both sets of substitutions). *Test:* a `cargo test` listing candidates and scores for five goals; p58 and p82 (zip with take/drop) are the target cases for merging; if merging does not reach them, record why here.
  Done 2026-11-28: `induct.rs` holds `Cand`, `induction_candidates` (now returns `Cand`s), `changing`, merging, flaws and `Prover::induct_cand`. Test `induct::tests::candidates_merged_flawed_scored` (five goals; fails with merging off and with flaws off). Gate: iso 68 → 72 (p57, p58, p60, p82), cum 70 → 73 (p57, p58, p82), lemmas-A 18, lemmas-B 3 → 7 (p57, p58, p82, zip-append-eq); nothing lost, mm0-c accepts all. With the flaw test off iso is 71 (p60 is the flaw test's).
  How merging is built, and its limits: a candidate has a substitution only when its def recurses once (one recursive call; `size`-style tree recursion does not merge). Two candidates merge when they change a common variable to the same term and agree on every variable both change; the score is the sum. The merged scheme does **not** have both case structures: it is the primary call's induction (`induct_def`, a measured def preferred over a lexicographic one) with the induction hypothesis at the union of the substitutions, given to `induct` as an `(ih ..)` citation over the goal's variables (the `ih_cites` path `defproof` already uses), the other changed variables generalized. The other defs' tests are left to the simplifier's own splits, which sufficed for p57, p58, p82. Merging into a lexicographic primary keeps only that primary's hypotheses (`induct_lex` takes no citations). Flaws: a candidate's fixed variables are those in argument positions no recursive call changes (`count`'s `n`); ACL2 vetoes in both directions, this flags only "changes what another holds fixed", and if every candidate is flawed the order is by score as before. Type predicates (`p_List_Nat xs`) are candidates and merge like any def.
- [x] **M1.5 (W) Hints `:induct` and `:use` on `"Goal"`.** `:induct (f x …)` and `:induct x` choose the scheme (`proof.rs::induction` has the validation to reuse); `:use ((:instance thm (v term) …))` adds the instance as a hypothesis of the goal (the existing `insts`). *Test:* a theorem that fails with the default scheme and proves with `:induct`; rev-drop from `lemmas/A.canon` with `:use` instances taken from agent A's proof.
  Done 2026-11-28: `:induct` (a call, a variable, or `t`) goes through `Session::induction` and inducts at once, with pushes on; `:use` items (a name, or `(:instance thm (v term) ..)`; unbound variables are this theorem's of the same name) become the `insts` citations `Session::hint` builds. Hints on other goal names, and the other hint keys, stay E016 until M3.5. Spec cases `defthm-induct-hint-chooses-the-scheme` / `defthm-induct-default-scheme-fails` (`rva` with a non-variable accumulator), `defthm-use-instance` / `defthm-without-use-is-stuck`, `defthm-use-unbound-variable`, `defthm-induct-not-recursive`.
  Not as written: rev-drop's instances in agent A's proof are at the case's variables (`(len-rev t)`, `(take-append-short (len (drop (- i 1) t)) (rev t) (list h))`); on `"Goal"` they would need `(cdr xs)`, which Canon's syntax has no name for. They need a hint on `Subgoal *1/2` (M3.5). Also: the converter (P1) now writes no hints for a proof that needs a person, since a partial `:induct` there did worse than the waterfall's own choice (sorted-insort, and p78 after it, were lost).
- [x] **M1.6 (F) Events `in-theory`, `enable`, `disable`; hint `:in-theory`.** As ACL2: `(in-theory (disable name …))`, `(in-theory (enable …))`. Names are theorems and defs. *Test:* a rule disabled before the theorem that needs it (stuck), enabled by hint (proven); a non-recursive def disabled so a rule about it fires.
  Done 2026-11-28: the event `(in-theory X)` (elab.rs) changes `Program::theory`, the disabled names; each `defthm` keeps a copy in `ThmSpec::disabled`, so the event applies to the theorems after it in the file whatever order they are proved in. `:in-theory X` on "Goal" changes it for that proof (`Session::waterfall`). `X` is `(disable n ..)` or `(enable n ..)` only (`hints::apply_theory`); other theory expressions, and names that are no theorem or def defined before, are E020. A disabled theorem is left out of `RuleBase::enabled_rules`; a disabled def is in `Prover::disabled` (prover.rs: the field, `Isolated`, `admit_expr`, and one check before "4. definitions"): it does not open, recursive or not, even while relieving hypotheses, except on constant arguments (ACL2's executable counterpart stays enabled). Lemmas proved isolated (type lemmas) do not see the theory; pushed clauses do. W002 uses the theory the rule was stated in. Spec cases `in-theory-*` (8); `cargo test hints::tests::theories`. Each was checked to fail with rule disabling or def disabling turned off. The max2 case (`in-theory-max2-disabled-needs-both-rules`): with max2 disabled, comm and assoc as rules prove `f-max2`, and with comm disabled too it is stuck; it needs assoc proved before comm, since rules are tried in the order they were proved (ACL2 tries the newest first). Not done: a nonrec def without a type lemma (one at a type variable) cannot be disabled usefully yet, since a rule's type hypothesis about its call is then not relieved (M2); and since rules are tried at a term before its def opens and helpers with type lemmas are held in the first pass, disabling a non-recursive def changes less than in ACL2.
- [x] **M1.7 (W) Retire the switches**, set the baselines, tick M1. Update `bench/README.md` with the `defthm.sh` modes.
  Done 2026-11-28: TRYALL, NOSCORE, NOPOOL, NORULES removed (HOLD, PERM went in M1.3); only `CANON_WF_DEBUG` is left. Baselines unchanged by it: iso 72, cum 75, lemmas-A 18, lemmas-B 7 (+store-types 8). M1's done-when holds — iso ≥ 67 with all of tier 1 (72), lemmas-A/B prove p20, p52, p53, p73, p78 (A: 18 of 22, including all five), mm0-c's verdict, no switch needed, the defprop/defproof suite passes — except that the box above (the 2.3 amendments) is the ADR author's to tick; M1 is not ticked until it is.

### M2. Type facts from the typing derivation

Done when: the store trial's type failures prove (`docs/trials/2026-11-27-store/rerun/LOG.md`, checks 20–51) and `infer_type`, `infer_nonrec_types`, `type_instance` and the lazy-helper retry (`set_lazy`, the two-pass loop in `wf_attempt`) are deleted.

- [x] **M2.1 (T) [design] Benchmark item and spike.** Add `bench/store/types.canon`: recursive defs that call a rebalancing helper on their recursive result, with a rule about the call (difficulties item 5), plus the trial's three workaround patterns written the natural way. Then prove the type lemma of one recursive def and one helper by the walk of 3.4, by hand-driven code, to settle the risks listed there. *Test:* the file's items are listed `open` in a new baseline `bench/baseline/store-types.tsv`; the two lemmas pass mm0-c.
  Merged 2026-11-28, reviewed by the coordinating session. With H1 merged first, `store-types` proves 8 of 13 by the existing search (the spike saw 1: the stale-cache crash H1 fixed stopped every item); the 5 open (`keys-bal-put`, `keys-bal-rm-min`, `cnt-ins-min`, `cnt-from-list`, `cnt-rm-min`) are the baseline M2.3 must prove.
  Done 2026-11-28 (branch `m2.1-types`, for review). `bench/store/types.canon`: the AVL store with plain `hgt`, plain `mk` inside nested-pattern rotations, `from-list` by `(cons (entry k v) rest)`, natural variable names; 13 `defthm`s, 12 open (`app-assoc` proves; it is there as a rule). Gate line `bench store-types file bench/store/types.canon` (the file is self-contained; `file` mode's `../defs.canon` is absent, which it tolerates). The walk is `rust/src/typing.rs`; `cargo test typing` proves by it the type lemmas of `bal`, `put`, `rm-min`, `ins-min`, `from-list`, `keys`, `cnt` (211 form steps in all) and mm0-c accepts them, where the prover's search fails on the first five (`bal`, `put`, `rm-min`, `ins-min`: too many steps; `from-list`: stuck). Turning the hook off makes `put` fail (the test discriminates). Findings:
  - **The approach works.** One kernel step per form, mirroring `Logic::term` (the walk returns the term and checks it is the def's body): variable = a fact; constructor and primitive = a fixed lemma instantiated, its hypotheses the arguments' facts; `if` and a clause's test = both branches by `casesd`, one when a fact decides the test (needed inside an induction case, whose other branch has no induction hypothesis); clause fields = a field lemma; call = the callee's lemma at the call's instance, recursive call = the induction hypothesis, found as a fact of the case. `induct_def`'s cases reach the walk through one hook in `Prover::ind_split` (`typing::leaf_hook`, a thread-local, so `Prover` gets no field).
  - **Nat subtraction:** a fixed lemma per operator and types (`prim/-/true/Nat,Nat/Nat`), by the closing step once. Works. **Division, remainder:** `c_nat_div`/`c_nat_mod` are built bodies (`Logic::div_body`), not Canon, so not walked; their fixed lemma is by `induct_def` following them, cases closed by the prover. Works (`halve`, `rem3` in `walk_risks`). (The prover's own `infer_size` on `c_nat_div` errors: `eqtrd: hypothesis 2 does not match`.)
  - **Fields of polymorphic datatypes:** a field's type is the constructor's field type at the pattern's instance; the field lemma (per type instance, constructor and field) is *derived*, not searched: the predicate's definition at `x` (`p_T_def`, or the MM0 definition when not recursive), the constructor test deciding its cases, the field's conjunct taken; for a tagged type, the other constructors' tags by `Prover::ground_ne` (made `pub(crate)`). A one-constructor type needs no test (the nested `(entry k v)` in an untested last `List` clause). A generic def gets its generic lemma (`p_List__`) and, at a call, the lemma at the call's instance, walked with the instance applied to every expression's type (`rv` at `Entry`, `append` at `Entry` and `Nat`); a field of type `A` has no predicate and needs nothing. Works.
  - **`:measure` defs:** `induct_def` goes to `induct_lex`; its cases' arguments are projections of a tuple, the defining equation has the parameters fixed by type (`(IF (p v) v d)`). The walk takes the scope (plain, Nat parameters fixed, all fixed) whose term is the equation's right side, and a fixed variable's fact by `IF_hd`. Works (`range`, `:measure (- hi lo)`; `cdown`, Nat measure).
  - **Interface methods, function parameters:** not done; `type_lemma` refuses a def with `nfun > 0`. A method's result is an `app` of a `fun` variable, of no known type. Where a method's result is only an `if` test (`ins` with `O.le`, the common case) nothing is needed beyond stating the lemma with the function variables. Where it is a value of a type with a predicate, the lemma needs a hypothesis per method (`A. x (p x -> p (app f x))`, as the laws are passed today): M2.3 decides.
  - **Still searched (small, fixed, per type or operator, never per def):** constructor lemmas, literals and primitives by the closing step, and the branch past a tagged match's last case (`NIL`: exhaustiveness, by the closing step's contradiction). M2.2 can derive the constructor and exhaustiveness lemmas as the field lemmas are.
  - **A bug found (for H1):** `Prover::restore_env` (and `Logic::rollback`) undo the kernel's terms but not `Logic`'s caches (`preds`, `pred_types`, `sizes`). A predicate first built inside a failing type-lemma attempt keeps its id, which later names another term: `canon check bench/store/types.canon` stops every item with E021 `c_mk: expected 4 args, got 1` (alone, `--only cnt-bal-put` proves). Very likely the `kernel.rs:1061` index-out-of-bounds crash too (difficulties item 2). The test builds the predicates first to avoid it.
  - **The interface M2.2 and M2.3 build on** (`typing.rs`): `Typing::type_lemma_at(&mut self, p: &mut Prover, name: &str, m: &Inst) -> KResult<u32>` (and `type_lemma` for `m` empty): the theorem `<c_f>_tyw[_inst]`, `holds (IMPLIES (p1 x1) .. (p (f x1 ..)))` with the hypotheses of `Logic::type_hyp` at the declared types under `m`, i.e. the statement `infer_type` proves, so `rule_of` makes it a type rule unchanged. The lemmas are cached by `inst_key` (`append@A=Entry`); callees are proved on demand, recursively. Inside: `Walk::expr(p, cx, c, e, sc, known) -> (E, Option<P>)`, the term of `e` and `G -> holds (p term)`. For M2.4 the `Typing` value moves onto `Prover` (or the session) so that `type_instance`'s on-demand use becomes `type_lemma_at`.
- [x] **M2.2 (T) The walk for non-recursive defs**, behind a switch, compared against the searched lemma on every def of the spec suite and benchmarks (same statement; report any def where one exists and the other does not). *Test:* `cargo test` over `bench/isaplanner/defs.canon` and the store.
  Done 2026-11-28 (branch `m2.2-walk`). Switch `CANON_WF_WALK` (2.4): `1` makes `infer_nonrec_types` take the walk's lemma (`typing::nonrec_rule`) for each def it would search, `cmp` runs both. The `Typing` lives on `Prover` (`walk`, as M2.4 planned); its cache is the environment (a lemma is looked up by its theorem's name, so a rollback cannot leave a stale id). *Test:* `cargo test walk_vs_search` (`typing.rs`), per file every def admitted, the search's lemmas made, then per def the search tries the comparison line, and mm0-c checks it all: `bench/isaplanner/defs.canon` 3 defs, 3 same; `bench/store/types.canon` 6 defs, `mx` same, `hgt` `mk` `rotr` `rotl` `bal` walk only (the search fails on them); the trial store (`rerun/store.canon`) 8 defs, 8 same. Disabling the walk turns all three tests red. Over the whole spec suite (`CANON_WF_WALK=cmp`, 194 cases) 26 comparisons: 22 same, 3 walk only (`hgt`, `mk`, `bal`), 1 neither (`f`, `(* x x)`: Nat times Nat is not linear, the closing step proves neither); over `lemmas/A`, `lemmas/B` and `bench/store/goals.canon` 8 defs same, `bal` walk only. **No def where the search proves the lemma and the walk does not; where both do, the statements are identical.** One was found and fixed: `double` = `(* 2 x)` was search only, as the walk's primitive lemma generalized the literal factor (`(* x0 x1)`); a literal factor of a product now stays in the fixed lemma (`prim/*/true/2,Nat/Nat`; `dbl` in `walk_risks`). Gate with `CANON_WF_WALK=1`: every baseline held, `store-types` 9 of 13 (`cnt-rm-min` newly proven); the baselines stay those of the default (switch off). Also: the M2.1 test's workaround (predicates built first) is gone, replaced by `refresh_defs` before a fixed lemma's proof (a predicate the walk builds is a def the prover must learn); `Prover::restore_env` now also forgets `rec_defs` entries of terms rolled back (shared-file edit, one line).
- [x] **M2.3 (T) Recursive, measured and generic defs.** *Test:* the same comparison; `store-types` proven.
  Done 2026-11-28 (branch `m2.2-walk`, the commit after M2.2's). Behind the same switch `infer_type` and `type_instance` take the walk's lemma (`typing::walk_rule`), `cmp` compares them. What the walk needed to state and prove the search's statements: a recursive def's lemma over its `_def` equation's variables (the search's names; function variables first); defs with function or interface parameters (the variables, the scope's template keys, a call's function terms by `Logic::targ_funs`, as `Logic::term` builds them; a method's or function parameter's result of a type variable needs no fact); a number-valued recursive def first without hypotheses, as `infer_type` (`(NATP (len xs))` for any `xs`: theorem `_tywu`), for which facts became lazy (a variable or field without one is an error only where one is used) and a parameter fixed by its type with no fact is split on `(p v)` (`v`, else the type's inhabitant, a fixed lemma `inh/T`). *Test:* `cargo test walk_vs_search_rec` (`typing.rs`; per def `infer_type` tries, then each generic def at each instance whose predicate exists via `type_instance`; mm0-c checks it all): `bench/isaplanner/defs.canon` 30 comparisons, 24 same, 5 walk only (`take`, `drop`, `filter`, `take-while`, `drop-while` at `A=Nat`), 1 neither (`map@B=Nat`: `(f h)` of type `Nat` needs a hypothesis about `f`); `bench/store/types.canon` 11, 6 same, 5 walk only (`put`, `rm-min`, `ins-min`, `from-list`, `append@A=Nat`); the trial store 28, 24 same, 2 walk only (`append@A=Entry`, `nth@A=Nat`), 2 neither (`run`, `mrun`: the last clause's nested pattern `(cons (cget k) rest)` is not tested in the def's term, and the walk has no fact that the entry is a `cget`; the search fails too); `walk_vs_search_rec_measured` (`mx` by `:measure`, numbers without hypotheses, `range`, `ins` with `O.le`) 8 same, `ins@T=Nat` walk only. Without the hypothesis-free attempt all four tests fail. Over the spec suite (`cmp`, 194 cases) 198 comparisons: 190 same, 3 walk only, 5 neither (`f` as in M2.2; `app@A=Nat` four times, `ctor/List_Nat/cons` stuck: the closing step does not open `p_List_Nat` there, the search fails too); over `lemmas/A`, `lemmas/B`, `bench/store/*.canon`, `defs.canon` and the trial's `PROOF.canon` 129: 117 same, 10 walk only, 2 neither (`run`, `mrun`). **No def or instance where the search proves the lemma and the walk does not; where both do, the same statement.** Gate with `CANON_WF_WALK=1`: every baseline held, `store-types` 13 of 13 (newly `keys-bal-put`, `keys-bal-rm-min`, `cnt-ins-min`, `cnt-from-list`, `cnt-rm-min`); with the switch off 8 of 13 as before (the baselines stay the default's; M2.4 switches over). `walk_risks` now proves `ins` too.
- [ ] **M2.4 (T) Switch over and delete the search.** Type lemmas become `:type-prescription` rules in `rules.rs`. A well-typed def whose walk fails is an internal error with the def and expression form named (it cannot be a user error). *Test:* the gate; the benchmark's failing time drops (record before and after here).

### M3. Clauses, goal names, preprocess, hints by goal name, nested induction

Done when: on the list lessons (`lessons/03-rewrite-rules.md`, `04-hints.md`) the goal names in Canon's output and the hints that address them match ACL2's transcripts in `test/transcripts/`.

- [x] **M3.1 (W) [design] Clause cleanup (preprocess).** Before a clause is pushed or reported: drop duplicate and subsumed literals and double negations, keep type literals only for variables that occur elsewhere, order literals as hypotheses were assumed. Pass interface laws to the lemma as hypotheses so goals under laws can be pushed. *Test:* `cargo test` on the clause of `tk-all`'s pushed case (5 literals or fewer); a spec case with an interface parameter that needs a push.
  Done 2026-11-28: `Prover::preprocess` in `waterfall.rs`, run on every pushed clause; it only drops literals (so the lemma is stronger and its instance is discharged by fewer facts): `T`, duplicates up to negation (`(NOT (NOT x))`, `(IF a NIL T)` as `(NOT a)`), conjunctions whose conjuncts are literals, literals about one variable found nowhere else, and literals about one variable `v` when `(EQUAL v c)` with `c` closed is a literal (true at `c`, or the clause is vacuous). Literals keep the order they were assumed in. Interface laws go into the lemma as kernel hypotheses (their bound variables are the lemma's last variables) and are discharged by the theorem's law hypotheses. tk-all's pushed clause: 12 literals to 4. The test is a spec case on the `CANON_WF_DEBUG` line (`defthm-pushed-clause-is-cleaned`; the spec runner now allows `VAR=value` before `canon`), not a `cargo test`; `defthm-push-under-interface-laws` is open without the change. Gate: cum 73 → 75 (p60, p61), the rest unchanged. Not done: equality substitution (`s1 := 0` throughout) needs the discharge to rewrite the facts, so it waits for M5.
- [x] **M3.2 (W) Goal names.** Name every clause by its path: `Goal`, `Subgoal n` for the leaves of a simplification pass, primes for re-simplification, `Subgoal *1/k` for induction cases, `*1.1` for nested pushes. Print them under `CANON_WF_DEBUG`. *Test:* names for three lesson theorems against the ACL2 transcript.
  Done 2026-11-28: `Pool::frames` (one per induction: label, number of cases, pushes) and `Pool::case`; `induct`/`induct_lex` call `wf_induction_begin`/`end` around `ind_split`, whose leaves call `wf_case_begin` (three one-line hooks in `prover.rs`). Names: `Goal`; `*1` for the induction on the original goal; `Subgoal *1/k`, numbered n down to 1 in the order of the def's `IF` tree (ACL2's order: for `(if (endp x) base step)` the base is `*1/2`); a clause stuck in `Subgoal *1/k` is `Subgoal *1/k'` and is pushed as `*1.1`, `*1.2` ..; its cases `Subgoal *1.1/k`. Printed under `CANON_WF_DEBUG`. Checked against ACL2 8.7 (`/nix/store/…-acl2-8.7/bin/acl2`; the ADR's `test/transcripts/` record only pass/fail, not names) on lesson 03's `len-app`, `app-assoc`, and `len-rev` without `len-app` (ACL2: `*1/2`, `*1/1`, `*1.1 (Subgoal *1/1'5')`, `*1.1/2`, `*1.1/1`): the same names, except that ACL2 counts simplification steps in primes (`'5'`) and Canon gives the simplified clause one prime. Not done: `Subgoal n` for the leaves of a simplification pass that splits (Canon's splits are internal to `prove`), and primes per step — both needed only for hints addressed to those goals (M3.5). Spec case `defthm-goal-names-as-acl2`.
- [x] **M3.3 (W) Settled-down and the step budget.** One deterministic counter per theorem, shared by pushes (no fresh 100,000 per push, no second lazy pass after M2.4). A push happens only when simplification no longer changes the clause. *Test:* a failing theorem's steps and time before and after (target: under 0.5 s per failing IsaPlanner property; record here).
  Done 2026-11-28, **target not reached** (see the trade-off below). `waterfall::BUDGET` = 110,000 simplifier steps per `defthm`, set once in `Session::waterfall` and shared by the simplify and induct attempts, both lazy passes, and every pushed clause (`push` no longer sets a fresh budget, and keeps what is left after `unisolate`). Lemmas about defs that a proof triggers (type lemmas, measures, subtype lemmas: cached, shared by later theorems) keep their own budgets in `prover.rs`, so a theorem's result never depends on whether an earlier one ran out inside one. M2.4 has not landed, so the lazy two-pass loop stays, but the eager pass runs only if the lazy one kept a call of a typed def closed (`Pool::kept_closed`, one line in `prover.rs` where `type_held` refuses to open): otherwise the eager pass is the lazy one again. On the 14 failing `iso` properties the second pass was always such a repeat (steps exactly halve). Settled-down: already so. `prove` calls the hook only after `simp` (rewrites to a fixpoint), `by_rule` and `prove_stuck` (splits on every `IF`); a check run at every hook call (re-simplify the goal, look for an `IF`) found all 145 clauses settled and `IF`-free (60 in `iso`; 85 in `cum`, lemmas A/B, store), so the hook's doc records it and nothing else changed. `CANON_WF_DEBUG` prints `NAME steps N of 110000, proved|failed`. *Test:* `cargo test budget_shared_and_deterministic`: rv-app fails in the same number of steps in four fresh sessions; tk-all proves in n steps, k of them in its pushed `*1.1`, and fails with a budget of n - 1 or n - k (with a fresh budget per push it would prove at n - k; checked against the old code).
  Failing `iso` properties, steps and time (`canon check`, before then after, run back to back; the machine was loaded, so CPU time (user) is the steadier number):

  | | p20 | p49 | p51 | p52 | p53 | p61 | p63 | p72 | p73 | p74 | p78 | p83 | p84 | p85 |
  | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
  | steps before (every step of the run) | 73,124 | 164,556 | 32,314 | 166,706 | 177,062 | 116,350 | 39,679 | 4,616 | 113,106 | 4,694 | 90,550 | 65,034 | 42,676 | 8,698 |
  | steps after (the theorem's budget) | 36,562 | 82,278 | 16,157 | 83,353 | 88,531 | 110,000 | 19,834 | 2,308 | 56,553 | 2,347 | 45,275 | 32,517 | 21,338 | 4,349 |
  | user s before | 3.77 | 8.52 | 0.13 | 7.84 | 11.25 | 1.44 | 3.86 | 0.17 | 4.13 | 0.14 | 2.29 | 2.03 | 2.70 | 0.44 |
  | user s after | 1.91 | 4.33 | 0.10 | 3.94 | 4.96 | 1.31 | 1.96 | 0.14 | 1.98 | 0.12 | 1.35 | 0.96 | 1.44 | 0.33 |

  Benchmark wall time, before then after, back to back: `iso` 86 s to 55 s (sum of per-file times 78.7 s to 47.9 s), `cum` 70 s to 32 s, lemmas A, B and store 76 s to 48 s; the full gate takes about 2 minutes 20. Same results everywhere.
  *The trade-off.* Only p51, p72, p74 and p85 fail under 0.5 s. Steps are not time: a step costs 5 µs in p51 and 50 µs in p49 or p53, whose pushed clauses carry up to 84 literals (the cost is in the size of the context, M5's irrelevance and M3.1's cleanup, not in the count). The budget cannot go lower: the largest proving theorems take 99,955 steps (p60 in `cum`) and 97,849 (cnt-bal-put in store), so 100,000 is the lowest that loses nothing, and 110,000 leaves 10% for changes to the rules; at the 10,000 or so that 0.5 s would need, store and `cum` lose theorems. Under 0.5 s needs cheaper steps in big clauses.
- [x] **M3.4 (W) Abandon-and-induct and `:otf-flg`,** nested induction depth as a named constant, `:do-not-induct`. *Test:* a theorem that proves only by inducting on the original (already the default; make the case explicit) and one that needs `:otf-flg t`.
  Done 2026-11-28: by default the top-level simplify runs with the hook off and a stuck goal is abandoned for an induction on the original (`defthm-proves-by-induction`, `defthm-without-otf-flg-abandons-the-split`); with `:otf-flg t` the hook is on from the start, each stuck clause of the top-level pass is pushed as `*1`, `*2` .. and the theorem stands or falls by them, with no induction on the original. `:do-not-induct t` on "Goal" stops after simplification (and turns `:otf-flg` off). The depth is `waterfall::MAX_PUSH_DEPTH` (2). Test: IsaPlanner p49 (`(butlast (append xs ys))`, split on `(null ys)`) proves with `:otf-flg t` and not without (`defthm-otf-flg-pushes-the-split-goal`); p61 also proves with it. Spec case `defthm-do-not-induct`.
  Also (after P2's guide found it): `:induct t` takes the waterfall's best candidate, as ACL2's `:induct t`, not `(induct)`'s default call.
- [ ] **M3.5 (F) Hints by goal name:** `:cases`, `:expand`, `:in-theory`, `:use`, `:induct`, `:do-not` on any named goal; a hint naming a goal that never appears is a warning. *Test:* one case per hint; p49 with a hint on its induction case.
  Partly done 2026-11-28 (not ticked): on "Goal", `:cases` (the `splits` `defproof`'s `cases` uses) and `:do-not` (`induct` = `:do-not-induct`; the other ACL2 process names accepted, no effect until M5; others E020). On `"Subgoal *1/k"` — the cases of the induction on the original goal — `:use`, `:cases`, `:in-theory`, `:do-not-induct`, `:do-not`: prepared at Goal (terms over the theorem's variables, taken into the case by `Prover::here`, as `defproof`'s citations are), applied by `wf_case_begin` and undone at the next case or the induction's end (`Pool::subs`, `Frame::restore`). A hint on a goal never reached is W004. Cases `subgoal-hint-*`, `goal-hint-cases`, `hint-do-not-names-processes`. Left, so not ticked: `:expand` (needs the opening rule, with M3.6), `:induct` on a case (the pushed clause is in another context, its variables `s0` ..), hints on pushed goals (`*1.1/k`) and primed names. p49 with a hint on its induction case: `:cases ((null ys))` on any of its three cases does not prove it (it proves with `:otf-flg t`, M3.4).
- [ ] **M3.6 (W) Unfolding.** Decide between ACL2's heuristic for opening a recursive call (open when the new calls' arguments already occur in the clause or are simpler) and Canon's rule plus `:expand`; implement the choice. *Test:* p58, p82; no regression in the baselines.

### M4. Key checkpoint reports

Done when: every failed case in the spec suite reports a checkpoint in Canon syntax.

- [x] **M4.1 (C) The checkpoint record.** The driver keeps, per theorem: the clauses simplification left before the first induction, and the clauses that failed under induction, each with its goal name. *Test:* `cargo test` on two failing theorems.
  Done 2026-11-28: `Pool::top` and `Pool::failed`, of `waterfall::Checkpoint` (goal name, push depth, literals and conclusion as logic trees, the near-misses noted in its context). `top` is the clause the top-level simplify pass is stuck at, named `Goal` (the statement under its type hypotheses) or `Goal'`. `failed` gets a clause when its push fails (name `Subgoal *1/k'`, before the checkpoints of its own proof), when it cannot be pushed (depth limit, binders: it fails where it is), and failing both, the stuck goal of the induction. The literals are the push's (`Prover::literals`: the facts after preprocess), so the induction hypothesis is among them, which the `(stuck …)` report's hypotheses (the conjuncts of `G`) left out. A clause from inside a push is translated back to the theorem's variables when the push fails; a push that succeeds drops what failed inside it. One per goal name. Test: `waterfall::tests::checkpoints_of_failing_theorems` (rv-ln without app-ln: `Goal`, `Subgoal *1/1'`, `*1.1/1'`, `*1.1.1/1'`; ln-app-sym: `Subgoal *1/2'`, `*1.1/2'`); without the translation it fails on `s0` in a nested clause. Seen on the way (M3.2's): rv-ln's step case is `*1/1` and ln-app-sym's `*1/2` (both defs match `nil` first); ACL2 8.7, on the same defs written with `endp`, calls the step case `*1/2` in both.
- [x] **M4.2 (C) Printing.** `(checkpoint NAME :goal-name "Subgoal *1/2'" :where … :hyps … :goal … :blocked … :near-misses … :counterexample …)` through the existing `report.rs` decoding, replacing `(stuck …)` for `defthm`. Fix difficulties item 3 (accessors in hypotheses, `:rewrites` without field names) while there. *Test:* spec cases; `:near-misses` now covers every enabled rule, capped.
  Done 2026-11-28: `Session::checkpoints` prints ACL2's selection: the top-level checkpoint, then those under the theorem's own induction (depth 0; the nested ones stay in the record). `Session::stuck` is split into the tree gathering and `case_report`, which both use, so a `defprop`'s `(stuck …)` is unchanged (01–10 pass unedited; the seven `(stuck …)` expectations for defthms in 11 now expect `(checkpoint …)`). `:suggest` is kept. Near-misses: every enabled rule that matched a term of the clause and whose condition failed (they all are in `Prover::rules` in a defthm), up to `NEAR_MISSES` = 8 (a stuck report keeps 4). Item 3: `shape_names` also takes apart calls whose `CAR`/`CDR` the terms use (`Shapes::calls`), printed in `:where` as `((ins x t) (node l v r))`; the counterexample search binds their names by `(match call (pattern t) (_ true))`, and suggestions that would name them are dropped. The `:looped` report decodes `:rewrites` with the induction's renames and `shape_names`, with a `:where`. `tidy` also reads `(if true a b)` as `a` (a type test). Spec cases `defthm-checkpoints-as-acl2` (rv-ln: Canon's `Subgoal *1/1'` is ACL2's `Subgoal *1/2''`, the same clause), `defthm-checkpoint-near-misses-every-rule` (5 near-misses; 4 before), `defthm-checkpoint-names-the-parts-of-a-call` (without the calls: `(consp (car (ins x t)))`), `defthm-looped-rewrites-name-fields` (before: `(f (tl (cdr _5998)))`). Not done: the clause's literals still carry the facts the simplifier kept beside their simplified forms (e.g. `(not (leaf (lft (ins x t))))` and `(not (= l tip))`), which ACL2's clause would not; and `?` (item 3's third bullet) is defproof's.
- [ ] **M4.3 (C) Step-limit failures** report `:opened`, `:splits`, `:looped` at the checkpoint where the counter ran out. *Test:* the p23 loop with `CANON_WF_PERM`'s successor (a deliberately looping rule pair).

### M5. Destructor elimination, fertilize, typed generalize, irrelevance

Done when: the generalization cases in `bench/` prove without the lemma ACL2 needs (add `bench/generalize/` with `rev-rev`-style cases and their ACL2 transcripts as M5's first act).

- [x] **L0 (L) [design] The tester gate** of 3.5, with the "rejected step" record for reports. *Test:* a false generalization is rejected and named with its counterexample; a deterministic seed (same output twice).
  Done 2026-11-28: `rust/src/lossy.rs` (`Prover::gate`, `Child`, `GateResult`, `Rejected`; the interface and the decision on untested clauses are under 3.5). Shared files: one field in `waterfall::Pool` (`gate`), the module in `lib.rs`. The tests are `cargo test` (`lossy::tests`): rev-rev with `(rev xs)` generalized to `ys`, `(= (rev ys) xs)`, is falsified by `ys = (list 0)`, `xs = nil` and recorded; two true clauses pass and are not recorded; the same output alone, after another clause, and with the variables renamed; a clause with `CAR` is untested and recorded. No spec case: nothing calls the gate until M5.
- [x] **M5.1 (L) Eliminate destructors.** `(car x)`/`(cdr x)` and typed fields of a variable known to be a constructor become fresh variables with their types as hypotheses (replace the spike's untyped generalization of parts in `push_subgoal`). *Test:* p49, p60, p61, p63.
  Done 2026-11-28: `lossy::Elim`, `Prover::elim_destructors` and `elim_restore` in `lossy.rs`, called from `Prover::push` (`waterfall.rs`; only the lemma's variables and literals changed there). A term `v` is eliminated when `(CONSP v)` is a literal of the clause (under any even number of `NOT`s) or a fact, `(CAR v)` or `(CDR v)` occurs, and `v` is a free variable of sort `obj` (a dummy too: induction cases bind their variables as dummies) not in an interface law, or a part of an eliminated term: so `(CDR x)` is eliminated in turn when it is known to be a cons. The lemma has `v` as `(CONS a d)` throughout, with `a`, `d` its variables, and drops the `(CONSP v)` literal; a type literal `(p_List_Nat v)` becomes `(p_List_Nat (CONS a d))`, which gives the parts their types (the typed fields of a record are `CAR`/`CDR` chains, so they are covered the same way). The lemma's instance at `a := (CAR v)`, `d := (CDR v)` is rewritten back to the clause by `CONS_CAR_CDR` and congruence (`holdseqd`, `mpbid`): the child is equivalent to the clause, so it is not gated (L0). The spike's generalization of `(CAR x)`/`(CDR x)` to variables unrelated to `x` is gone; a destructor of a term not known to be a cons stays a term. Gate: iso 72 → 76 (p49, p51, p61, p63), cum 75 → 77 (p49, p63); p60 already proved in both (p61 in `cum`), so all four of the test prove now in `iso` and in `cum`; lemmas-A 18, lemmas-B 7, store-types 8, generalize 0 of 5 unchanged; mm0-c accepts all. The rev-rev pushed clause is now the true `(= (rev (append (rev d) (list a))) (cons a d))` under the induction hypothesis (ACL2's `Subgoal *1/3''` after its elimination); proving it is M5.2 and M5.3. Spec case `defthm-push-eliminates-destructors` (p63 as `last-drop`, and that clause). `defthm-without-otf-flg-abandons-the-split` changed: p49 now proves by the induction on the original too, and the case checks that the split is abandoned (`*1 (the initial Goal)`) and the theorem proved.
- [ ] **M5.2 (L) Fertilize.** Use an equality hypothesis (the induction hypothesis first) to rewrite the conclusion, then drop it; gated. *Test:* a case from `bench/generalize/`.
- [ ] **M5.3 (L) Generalize.** Replace a non-variable subterm common to both sides or to hypothesis and conclusion by a fresh variable typed by the term's type (from M2's type lemmas); gated. *Test:* `rev-rev` without `rev-append` supplied by hand if ACL2 needs it; the rejection report.
- [ ] **M5.4 (L) Eliminate irrelevance.** Drop literals sharing no variable with the rest; gated. *Test:* a pushed clause that only then inducts.

### M6. The advisor

Done when: on the store trial's failed checkpoints `canon advise` proposes a lemma that the ordinary check verifies.

- [ ] **M6.1 (A) `canon advise NAME` skeleton:** rerun the theorem, take its checkpoints, print candidates without verifying. Candidates: generalized checkpoints, near-miss equations, today's `:suggest`.
- [ ] **M6.2 (A) Verify:** test each candidate, apply it to a scratch copy of the file, run the committed check; lemmas must prove alone. Print only verified edits, lemmas before hints.
- [ ] **M6.3 (A) Hint candidates:** other induction schemes (the next-scored candidates), `:expand`, `:cases`, `:use`, disabling a rule from `:looped` or a near-miss.
- [ ] **M6.4 (A) `--fix`** writes the first edit. *Test for all:* p20, p52, p53, p73 alone (they need a lemma; finding 9) get a verified lemma; the store checkpoints.

### M7. Port and delete

Done when: the suite passes with no `defprop`/`defproof`, and the store trial is rerun against ACL2.

- [x] **P1 (P) Conversion script** `bench/to-defthm.mjs`: `defprop` + `defproof` to `defthm` with hints where the steps map (`induct` → `:induct`, `use` → `:use` or nothing, `cases` → `:cases`), and a list of proofs that need a person. Start now; it is how the spec suite gets ported. *Test:* its output for `bench/isaplanner/agents/A/PROOF.canon` checks.
  Done (`test/to-defthm.test.mjs`, in the full gate). Agent A: 22 theorems, 17 converted mechanically, 5 need a person (sorted-insort, take-all, drop-all, rev-drop, rev-take: steps inside a `case`, which want hints on `Subgoal *1/k`, M3.5); 18 of 22 prove with `--bare` against 22 of 22 for the original, the same 18 as `lemmas/A.canon`'s baseline (rev-drop and rev-take open, so p72 and p74 too). Three of the five that need a person prove anyway. Agent B: 3 of 10 mechanical; the store rerun: 52 of 70.
  Hints that map are written ACL2-style, `:hints (("Goal" :induct (f x) :cases (e) :use ((:instance thm (v term)))))`; today's `canon` ignores them (M1.2), so `--bare` drops them. A theorem whose right side contains an instance of its left side (p52, p53) gets `:rule-classes nil`.
- [ ] **P2 (P) The guide.** `cannon-lisp-core.md` rewritten section by section as features land: `defthm`, rules and `in-theory` (from M1), the waterfall and checkpoints (M3–M4), where typed Canon and ACL2 differ. Its examples run in `test/lessons.mjs`.
  M1 sections written (2026-11-28): "Theorems" with Rules, Theories, Hints, What the waterfall does; pointers from Properties and Proofs. Its examples run as `test/spec/13-theorems.canon` (19 cases), not `test/lessons.mjs`, which checks the untyped ACL2 lessons in `lessons/` with the JS checker and cannot read typed Canon.
- [ ] **M7.1 Port `test/spec/05`–`07`, `10`** and the trials used as benchmarks to `defthm`.
- [ ] **M7.2 Delete** `proof.rs`'s step interpreter, `defprop`, `defproof`, `ask (plan …)`, the E-codes only they raise, `bench/run.sh`.
- [ ] **M7.3 Rerun the store trial** with a fresh agent against the ACL2 numbers (12 minutes, 1 check) and write it up in `docs/trials/`.

### Hardening (any time)

- [x] **H1** Reproduce and fix the `kernel.rs:1061` index panic (`canon check --only dblr.measure.1,dbll.measure.1,to-list-rotr` on the store rerun; `ask (simp (mk l k v tip))`).
  Done: a failed type lemma (plain `hgt`) built `Tree`'s predicate inside a snapshot and its rollback dropped the term but left `Logic::preds` caching it; the next def's type lemma applied the stale id. `Logic::restore` now also forgets the logic's caches past the snapshot (`prover.rs` `restore_env` calls it, one line). Case `type-predicate-survives-failed-type-lemma` in `test/spec/12-hardening.canon`.
- [x] **H2** `canon check -o CERT` without `--verdict` writes nothing and says nothing (difficulties item 4).
  Done: `gate.rs` wrote the certificate only inside the `--verdict` branch. It now writes it whenever `-o` is given, as the guide says (every run leaves a certificate), and a failed write prints to stderr and makes the exit status 1. Case `certificate-written-without-verdict` in `test/spec/12-hardening.canon`.
- [x] **H3** An induction hypothesis `(= term variable)` rewrites the variable into the term until the depth limit (difficulties item 4); with global rules this can come from any rule. Orient equations between a term and a variable toward the variable.
  Done: the loop of check 62 was not the hypothesis (`(= term var)` facts already rewrote the term to the variable) but `equal_by_eta`: to close `(= (cons (entry k v) rest) xs)` it wrote `xs` as `(CONS (CAR xs) (CDR xs))` everywhere, inside the left side too, the simplifier folded it back and they went round. It now rewrites each side only where its counterpart is a CONS, and `deep_eta` also writes out the car (records in a list). The orientation itself: a fact `(= x (f x))` was not used (it cannot rewrite x); it is now `(f x) = x` (`saturate`), and a theorem `(= x term)`, which `rule_of` made no rule, is the rule `term -> x` (`Rule::flip`, `cited_eq` turns the proof round). Cases `ih-term-equals-variable-over-records`, `ih-variable-equals-term`, `rule-variable-equals-term` in `test/spec/12-hardening.canon`.

Found while writing the guide (P2, 2026-11-28); each is a gap the guide or a `13-theorems.canon` case states, so fix the case and the guide together:

- [x] **H4** A `(not P)` conclusion is no usable rule: with `mem` disabled, `(not (mem x nil))` does not reprove itself; `(= (mem x nil) false)` works. ACL2 rewrites `P` to false. (`rules::rule_of`.)
  Done: `rule_of` makes `(not P)`, `P` not a variable, the equation `P = NIL` (`Rule::neg`); `cited_eq` turns the rule's `holds (NOT P)` into `P = NIL` by `NOT_e` (one line in `prover.rs`). Case `guide-rules-not-conclusion` in `test/spec/13-theorems.canon`.
- [x] **H5** `canon check --only NAME` drops the theorems before NAME, so their rules are missing (rev-rev is stuck alone, proved in the full check).
  Done: when a wanted item is a `defthm`, `gate.rs` first tests and proves, in file order and without printing, every property with a proof before the last such item, as the full check does, so the rules come from real proofs in the same session (no rule is assumed; `--only` never runs the verdict). Only the named items are printed. Case `guide-defthm-only-proves-earlier-theorems` in `test/spec/13-theorems.canon`.
- [ ] **H6** A disabled non-recursive def still opens under a recursive call (`(len (dbl xs))` proves with `dbl` disabled; probably the lazy/second pass bypasses the `disabled` check at "4. definitions" in `prover.rs`).
- [ ] **H7** A rule about a disabled def whose body calls a generic def (Base's `append`) cannot fire: its type condition fails (the near-miss shows it as `true`). Likely M2.
- [x] **H8** A theorem whose left side does not bind every variable becomes no rule silently; 3.3 says warn until R3.
  Done: W003 `(warning NAME :code W003 ".." :vars (b))` for a `defthm` (not a `defprop`) whose rule `rules::unbound_vars` finds variables its pattern leaves unbound (`proof.rs`, after `add_rule`). Case `guide-rules-free-variable` in `test/spec/13-theorems.canon`.
- [ ] **H9** Rules are tried oldest first; ACL2 tries the newest first (the max2 case needs `max2-assoc` before `max2-comm`). Changing the order moves baselines: measure.
- [x] **H10** An E020 in a `defthm`'s options stops the whole file (`(gate main.canon SPEC-OPEN)` with no items); a bad option should open only that theorem.
  Done: `elab.rs` `defthm` keeps the error of `hints::parse` (or of a hint's `:in-theory`) in `Program::thm_errors` and elaborates the theorem with no rule; `prove_prop1` fails it with that error, so the gate prints the error and `(open name :code E020)`, and a `:use` of it is blocked. Case `guide-defthm-option-error-opens-the-theorem` in `test/spec/13-theorems.canon`.
- [ ] **H11** Reports and queries: `:looped`'s `:rewrites` prints terms uncapped (thousands of nested `rev`); the gate's `:uses` lists only `:use` instances, not the rules a proof used; `ask (simp ..)` ignores global rules, `ask (plan ..)` shows the old default induction, `ask (rules f)` lists defthms as `(defprop name)`.
- [ ] **H12** Pushed clauses keep `(IF e T NIL)` next to `e` and `(NOT (NOT (CONSP s)))` under an `IMPLIES` (M3.1 misses literals nested in implications, i.e. induction hypotheses); some have 26 or 79 literals.
- [ ] **H13** `mx-assoc` is stuck with hypotheses `(not (= a 0))` and `(< a 1)` for a Nat `a`: a missed contradiction, or a decoding that hides the real hypotheses.
- ~~The push's untyped generalization of `(car x)`/`(cdr x)` (finding 7's pushes) can make a true clause false (rev-rev: the fresh variables lose their link to `x`). That is M5.1 (destructor elimination with the equation), not a separate task.~~ Done by M5.1.

## 6. Risk register

| Risk | State | Mitigation |
| --- | --- | --- |
| Committed induction choice proves less than trying several | retired for IsaPlanner (finding 1) | score and merging (M1.4), `:induct`, advisor (M6.3) |
| Global rules loop or block | understood (findings 3, 4) | loop-stopper, warnings, `:rule-classes nil`, `in-theory` (M1.3, M1.6) |
| Nested induction cannot be built on a prove-or-stuck simplifier | retired (finding 5) | 3.2 |
| Kernel proof of "children imply clause" for lossy steps | retired by the same mechanism (lemma, instantiate, discharge) | 3.2 |
| Type lemmas from the derivation have a hard case | **open** | M2.1 spike before the build |
| Goal names cannot match ACL2's with binary splits | **open** | M3.2; the ADR only requires the list lessons |
| Tester gate decodes a clause wrongly and rejects a good step, or accepts a bad one | **open**; accepting is harmless to soundness (the kernel checks), rejecting costs completeness | L0: "cannot test" is a miss; record every rejection |
| Failure is slow | **open**, halved by M3.3 (one budget per theorem, no repeated lazy pass); still 1 to 5 s for big pushed clauses | M2.4, M5 (smaller clauses) |
| Parallel edits to `prover.rs` | process | module map (3.1), rule 7 |
