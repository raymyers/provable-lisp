# ADR 0003: A committed ACL2-style waterfall, with search only as an advisor

- Status: accepted (2026-11-28)
- Date: 2026-11-28
- Supersedes: ADR 0002 decision 5 (the specified closing step, cited rules
  only, proof steps chosen by the user). The rest of ADR 0002 stands: Rust,
  mm0-c as the kernel, the module split.

## Context

Canon's proofs are structured: the user chooses inductions, case splits and
lemmas with `defproof` steps, and `auto` closes each case by a procedure the
guide specifies completely. It never generalizes, never chains rules, and uses
only the rules a proof cites. The store trial
(`docs/trials/2026-11-27-store/`) measured the cost of this. A fresh Canon
agent took 52 minutes and 67 checks. A fresh ACL2 agent took 12 minutes and 1
check, by reading ACL2's checkpoints and adding lemmas, which then helped every
later proof (`notes/canon-prover-difficulties.md`).

We compared two waterfalls before choosing a replacement.

**ACL2's waterfall** is a fixed pipeline of clause transformations that never
backtracks. In order: apply hints, preprocess, simplify, settled-down,
eliminate destructors, fertilize, generalize, eliminate irrelevance, push to
the induction pool. A process either misses (the next one runs) or hits: the
clause is replaced by its children, which go back to the top. Induction waits
until no other process applies. Its scheme is scored from the recursive calls,
and when the top goal has already been split, ACL2 abandons that work and
inducts on the original conjecture. The only search is the user's `:or` hint.
The intelligence is in the rewriter and the user's rule base. Every step is
justified by "the children imply the clause", which suits an MM0 certificate.

**samth/waterfall** (Lean 4, v0.2.0) is a backtracking search over tactic
moves: close, prepare, hypotheses, rules, library, forward, functions,
induction. It runs iterative deepening by structural depth and solver
strength, delegates leaves to `simp_all`, `grind` and `omega`, and keeps the
whole agenda in every checkpoint, because Lean's shared metavariables couple
sibling goals. Its `.committed` mode imitates ACL2: ordinary work before
induction, commit on first progress, one restart to the original conjecture.
When it fails it can only report how many attempts it exhausted.

Why commitment, for a prover used by agents:

1. **A failure has one location: the checkpoint.** A search that fails has
   only an exhausted tree to report. The Method needs the place where the rule
   base ran out.
2. **Friction builds the library.** If the only way to make a proof go
   through is a new rule or a theory change, the knowledge is kept and helps
   every later proof. Search lets proofs succeed by paths nobody records.
3. **Stable, deterministic proofs.** The result depends on the clause and the
   enabled rules, not on budgets, timing or search order.
4. **Fast failure.** A committed pass is roughly linear and fails in seconds,
   which keeps the agent's loop short.
5. **Simple implementation and certificates.** No rollback, no fairness
   bookkeeping; each process proves its children imply its clause.

Commitment only costs something at the steps that can lose provability:
generalization, eliminating irrelevant hypotheses, fertilization (which drops
the hypothesis it used), and the choice of induction. Simplification, which
preserves equivalence, does not need lookahead. These few steps are where we
spend effort. They are also where Canon has something neither system has: a
counterexample tester that knows the types.

## Decision

1. **A complete replacement of Canon's proof layer.** Breaking the current
   implementation is acceptable on this branch. The front end stays: reader,
   types, elaborator, evaluator, tester, audit and gate.

2. **Typed Canon with ACL2 names.** Programs keep Canon's datatypes, `match`,
   type checking and interfaces. Events and hints take ACL2's names where ACL2
   has one:

   | Now | Becomes |
   | --- | --- |
   | `defprop` + `defproof` | `defthm`, with `:hints` and `:rule-classes` |
   | `(induct (f ..))` | `:hints (("Goal" :induct (f ..)))` |
   | `(use lemma)`, `(use (lemma args))` | `:use ((:instance lemma ..))`, or nothing: proved theorems are already rules |
   | `(cases e)` | `:cases (..)` |
   | `(case pattern ...)` steps | hints addressed by goal name |
   | `(have term)` | a lemma (`defthm`) |
   | `?`, `todo` | checkpoints; `skip-proofs` for an admitted gap |
   | `defun`, `deftype`, `definterface`, `defimpl`, `declare` | unchanged (`defun` is already ACL2's) |

   Further names (`in-theory`, `enable`, `disable`, `deftheory`, `:expand`,
   `:do-not`, `:do-not-induct`, `:otf-flg`) follow ACL2's meaning. Where typed
   Canon and ACL2 disagree, the difference is listed in the guide.

3. **Rules are global and enabled, as in ACL2.** Every `defthm` becomes a
   rule when it is proved. The default rule class is `:rewrite`; others
   (`:linear`, `:type-prescription`, `:forward-chaining`, `:elim`,
   `:generalize`, `:induction`, `nil`) are added as needed. `in-theory` controls
   what is enabled. A checkpoint therefore points at a missing or misoriented
   rule, and each lemma improves later proofs.

4. **The waterfall is committed.** A goal becomes clauses (hypotheses and a
   conclusion), and each clause passes through ordered processes:

   | Process | Does | Loses provability? |
   | --- | --- | --- |
   | apply hints | the hints for this goal name | depends on the hint |
   | preprocess | facts from hypotheses, propositional normalization, non-recursive defs | no |
   | simplify | rewriting with enabled rules, Canon's unfolding rule, type facts, linear arithmetic, case splits into clauses | no |
   | settled-down | marks that simplification has stopped changing the clause | no |
   | eliminate destructors | accessors of a typed value become a constructor pattern | no |
   | fertilize | uses an equality hypothesis (usually the induction hypothesis), then drops it | yes |
   | generalize | replaces common non-variable subterms by fresh typed variables | yes |
   | eliminate irrelevance | drops hypotheses that share no variables with the rest | yes |
   | push | sends the clause to the induction pool | — |

   A hit replaces the clause by its children, which re-enter at the top.
   Nothing is undone. Induction runs on pooled clauses after all other work:
   candidate schemes come from the recursive calls (the current heuristics,
   then scoring and merging). If the original goal was split before anything
   was pushed, the prover inducts on the original instead, unless `:otf-flg`
   says otherwise. Inductions nest up to a fixed depth. Every process emits a
   kernel proof that its children imply its clause, so the certificate is the
   chain of those proofs, checked by mm0-c.

5. **Lossy steps are gated by the tester, not by search.** Before the prover
   commits to a step that can lose provability, it tests the resulting clause.
   If the clause is falsifiable, the step counts as a miss and the next process
   runs (or the next induction candidate). The tester's seed is derived from
   the clause, so results are deterministic. A rejected step is recorded and
   reported ("generalizing `(rev x)` to `y` is falsified by `x = (list 1 2)`").
   An original goal that the tester falsifies stops at once, with the
   counterexample.

   Generalization is typed: a new variable gets the type of the term it
   replaces as a hypothesis. ACL2 needs `:generalize` rules for this.

6. **Type facts come from the typing derivation.** Every def has passed the
   type checker, so the elaborator emits each def's type lemma by a
   fixed-shape proof, one step per expression form, which cannot fail for a
   well-typed def. This replaces the type lemmas found by proof search, the
   main cost in the store rerun (difficulties, item 1). These lemmas are the
   `:type-prescription` rules the simplifier relies on.

7. **Failures report key checkpoints.** Goals have ACL2 names (`Goal`,
   `Subgoal 2`, `Subgoal *1/3'`), and hints can address them. A failed
   `defthm` reports its key checkpoints in Canon syntax:
   - the clauses that simplification left before induction;
   - the clauses that failed under induction;
   - with `:where`, `:blocked`, `:near-misses`, `:counterexample`, and the
     lossy steps the tester rejected (existing `report.rs`, extended).

   Step limits are deterministic counters, never time. Running out of steps is
   a failure at a checkpoint, reported with `:opened`, `:splits` and
   `:looped`.

8. **Search lives in an advisor, outside the checked semantics.** `canon advise
   NAME` (or `canon check --advise`) starts from a failed theorem's checkpoints
   and searches what the waterfall does not:
   - candidate lemmas: generalized checkpoints, near-miss equations, the
     current `:suggest` candidates;
   - other induction schemes;
   - `:expand`, `:cases` and `:use` hints;
   - disabling a rule that fired too early.

   Each candidate is first tested, then applied to a scratch copy and verified
   by the ordinary committed check. Lemmas must prove on their own too. Only
   verified edits are printed, as ordinary events and hints, best first,
   lemmas before hints (a lemma helps every later proof). `--fix` writes the
   first one into the file. A proof never depends on the advisor; once an edit
   is in the file, the file proves without it.

9. **What stays and what goes in `rust/`.**
   - Kept: `kernel`, `logic`, `linear`, `elab`, `eval`, `testing`, `report`,
     `audit`, `gate`, `ask`.
   - Reorganized: the simplifier in `prover.rs` becomes the simplify process,
     with global rules in place of cited ones.
   - Replaced: the proof-step interpreter in `proof.rs`, by the waterfall
     driver and hints.
   - Rewritten: the spec suite (`test/spec/`), the guide (`cannon-lisp-core.md`)
     and the benchmarks (`bench/`), all in `defthm` form.

## Milestones

| | What | Done when |
| --- | --- | --- |
| M1 | `defthm` with global rules; the waterfall driver with the simplify and induction processes built from the current prover; `:induct` and `:use` hints | the IsaPlanner properties prove as `defthm`s with mm0-c's verdict |
| M2 | Type facts from the typing derivation | the store trial's type failures prove; the type-lemma search is removed |
| M3 | Clauses and goal names; preprocess and settled-down; hints by goal name; abandon-and-induct-on-the-original; nested induction | goal names and hints match ACL2's on the list lessons |
| M4 | Key checkpoint reports | every failed spec case reports a checkpoint in Canon syntax |
| M5 | Eliminate destructors, fertilize, typed generalize, eliminate irrelevance, each gated by the tester | the generalization cases in `bench/` prove without the lemma ACL2 needs |
| M6 | The advisor | on the store trial's failed checkpoints it proposes a verified lemma |
| M7 | Port the guide, spec suite and benchmarks; delete `defproof` and the steps | the suite passes; rerun the store trial against ACL2 |

## Implementation notes

**Build and test** (see `rust/PORT.md`; node comes from Nix):

```sh
export PATH="$(rust/toolchain.sh):/nix/store/y4h6rziz1rs4cnxk0jq7q0yqs7vhbrfw-nodejs-18.12.0/bin:/nix/var/nix/profiles/default/bin:$PATH"
(cd rust && cargo build --release)
CANON=$PWD/rust/target/release/canon node test/spec.mjs   # 161 of 161 before this ADR
bench/run.sh bench/isaplanner > results.tsv               # 73 of 86 before this ADR
```

**Starting points for M1:**
- `rust/src/elab.rs`:
  - `defthm` is rejected with E014 in the event dispatch (around line 595);
  - `defprop` (line 911) and `defproof` (line 980) show how a property and its proof are parsed.
- `rust/src/proof.rs`:
  - `prove_named`, `prove_prop1`, `prove_prop2` build the goal;
  - `prove_goal` runs either `induct_def` or `prove_leaf`. The waterfall driver replaces this choice.
  - Rules reach the prover through `Hints.rules` and `Prover::set_rules`. Global rules mean passing every proved, enabled theorem (`prover::rule_of`) instead.
- `rust/src/prover.rs`:
  - `prove_leaf` and `prove_case` form the simplify process;
  - `induct`, `induct_def`, `induct_lex`, `ind_split` form the induction process. Its cases are closed by `prove_case` today, and the waterfall must recurse there instead.
  - `proof.rs::default_call` and `induction` choose the default scheme.
- `rust/src/gate.rs` runs the items and prints their status; `rust/src/report.rs` prints stuck reports.

**M1 done criterion, made precise:**
- Each of the 86 IsaPlanner properties, written as a bare `defthm` with no hints, proves at least where tier 1 of `bench/run.sh` did (67).
- The 13 that need lemmas prove once the agents' lemmas (`bench/isaplanner/agents/`) are stated as earlier `defthm`s, with nothing cited.
- All with mm0-c's verdict.

**Regression baseline:** keep `defprop`/`defproof` working until M7, so the spec suite and the benchmark remain a baseline while `defthm` grows beside them. Delete them in M7.

**Settled questions** (2026-11-28):
- Type facts from the typing derivation come right after M1, as M2. With global rules, type facts found by search would make the store trial's type-condition failures show up in every proof.
- The exact set of ACL2 hints is the implementer's choice. Start with `:induct` and `:use`, add others (`:cases`, `:expand`, `:in-theory`, `:do-not`, `:do-not-induct`, `:otf-flg`) when a benchmark or spec case needs them, and keep ACL2's meaning for each.

## Consequences

- Most of the work moves into the rewriter and the rule base, as in ACL2.
  `auto`'s deliberate weakness (no chaining, no free-variable search) has to
  go. The bugs ADR 0002 traced to those heuristics have to be fixed rather
  than avoided. The kernel still checks every step, so these are completeness
  bugs, not soundness bugs.
- Global rules can loop or slow every proof. We need loop detection that
  names the rules involved (the current `:looped`), and `in-theory` has to be
  in the guide from the start.
- Proofs get shorter and less explicit. They depend on the enabled theory, so
  adding a rule can change a later proof, as in ACL2. The advisor and
  checkpoints are how a user recovers.
- The guide's promise changes from "`auto` is fully specified" to "the
  waterfall is deterministic and reports where it stopped".
- Existing Canon proofs keep running through M6 as the regression baseline.
  In M7 they are ported to `defthm`, and the old forms are deleted.
