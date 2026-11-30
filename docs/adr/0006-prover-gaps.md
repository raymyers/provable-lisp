# ADR 0006: Known prover gaps, and the decisions they wait on

- Status: in progress (proposed 2026-11-30). Sections marked **Decision:
  pending** have not been decided. The others record gaps whose fix needs no
  decision, only work; as of 2026-11-30 those are done, except the parts
  noted as still open in 3.4, 3.5 and 3.8.
- Date: 2026-11-30

## Context

The committed waterfall (ADR 0003), mutual recursion (ADR 0004) and the
editor's incremental checking (ADR 0005) are in place. A user's own work in
the editor found most of the gaps below:
- a small imperative language with a compiler to a stack machine;
- an evaluator with fuel;
- association-list states.

Each gap is either:
- **a logic gap:** the base theory (`acl2.mm0`, the trusted statements) cannot
  express what is needed, so fixing it changes what we trust; or
- **a prover gap:** the theory can express it, but the prover does not find
  the proof, so fixing it is only work, since mm0-c checks whatever the
  prover builds.

Every gap fails safe. The prover stops, or gives an error. Nothing wrong
reaches mm0-c.

## 1. Lambdas that capture a variable (logic gap)

**Decision: pending.**

**What fails.** Proofs about a def whose lambda argument captures one of the
def's own parameters or locals:
```lisp
(defun add-all ((k Nat) (xs (List Nat))) (List Nat) (mymap (fn (x) (+ x k)) xs))
```
The def runs and tests. A proof that opens it is refused with E016. The error
names the lambda and the captured variable, and suggests two workarounds:
- prove the generic theorem with the function as a parameter;
- write the step as a named def that takes the captured value as an
  argument.

Proofs that unfold `fold` over a lambda, such as `sum-append` with
`(fold (fn (x acc) (+ x acc)) 0 xs)`, stop at checkpoints of the form
`(app (lam ..) (cons ..))`, for the same underlying reason.

**Why.** A function argument is a `lam` term in the logic. These proofs need
to replace a function argument by an equal one. One case is replacing
`x := tuple` under the binder in a recursive def's equation. Another is the
congruence lemma of a non-recursive def with a function argument. The base
theory has:
- `app`, `appeq`;
- `lam` with `lam_beta`;
- `feq` (extensional equality, `A. x f @ x = g @ x`), only as a definition;
- the function quantifier `alf`.

It has no rule that lets `feq` functions replace each other inside a term, and
no congruence for `lam` under its binder. Lambdas that capture only a
theorem's own variables already prove, because no such replacement is needed.

**Options.**
- **A. A function-extensionality substitution axiom.** For example, Leibniz
  substitution over the function quantifier: from `f == h` and a property of
  `f`, conclude it of `h`. This is stated once with a bound function variable
  `{g: fun}` and a `wff g`. It is the most general option. It strengthens the
  logic with extensionality for `fun`, which is standard and consistent with
  the set-theoretic reading of `fun` as total functions on objects. It is
  stronger than ACL2, which has no function objects.
- **B. Congruence for `lam` only.** If `A. x a = b`, then `(\ x, a) = (\ x, b)`
  as terms. This needs an equality on `fun`, which does not exist. It could be
  phrased as `feq`, plus the `appeq`-style congruence of each def in its
  function arguments, but MM0 cannot state that as one axiom for all defs.
  Each def would need its own, as a theorem or an axiom.
- **C. No change to the logic: compile captures away.** Lambda lifting: the
  elaborator turns a capturing lambda into a named def that takes the
  captured values as extra arguments. Then the higher-order def is
  instantiated with an argument that captures nothing. This needs no new
  trust. It changes what a checkpoint shows: the lifted def's name instead of
  the lambda. It also needs the higher-order def's template instance to pass
  the captured values through.
- **D. Leave it.** Keep E016 and its workarounds.

Option C is the only one that keeps the trusted base unchanged, and it should
be tried before A. Choosing A or B means editing `acl2.mm0`, which is a
decision about what Canon trusts. It also needs proofs in `acl2.mm1` and an
update to the base theory's header comment, which says the axioms are
Kaufmann and Moore's.

## 2. String operations (logic gap for some, prover work for others)

**Decision: pending.**

**State.** String literals are in the logic (commit "string literals in
proofs"):
- a literal is `STR (CONS (CODE_CHAR n) ..)`, ACL2's own encoding;
- `STRINGP` of a literal holds;
- two literals that differ are proved unequal through `COERCE_STRING_LIST`
  and the character-code axioms.

Characters with codes 0 to 255 only, as in ACL2. Canon has no string
operations at all, in evaluation or in the logic, beyond `=`.

**What is open.**
- **Which operations.** At least length, append, and perhaps character
  access, comparison and conversion to and from numbers.
- **How they enter the logic.** Each can be defined from the existing base
  theory, with no new axioms:
  - length as `len` of `(COERCE s 'LIST)`;
  - append as `STR (append (COERCE a 'LIST) (COERCE b 'LIST))`.

  Their facts then come from `COERCE_STRING_LIST`, `CHARACTER_LISTP` and
  list lemmas. This is prover work, not a logic change. The choice is whether
  they are Canon defs in Base or built-in operations with their own
  simplifier steps.
- **The character range.** Canon's evaluator is Unicode, while the logic
  covers codes 0 to 255.
  - **Option (a):** keep the logic's range and make an out-of-range character
    an error in proofs only, as now.
  - **Option (b):** restrict Canon's `String` to that range everywhere, so that
    evaluation and logic agree.
  - **Option (c):** encode strings in the logic as lists of code points, not
    ACL2 strings. That leaves ACL2's string axioms behind.

  If operations such as length exist in both evaluation and logic, (a) lets
  them disagree about out-of-range strings: length would count code points
  where the logic cannot express the string. That has to be settled before
  length is added.
- **String against number.** Distinctness is not done, because Canon's typed
  `=` never compares the two. This would only matter with dynamic values.

## 3. Prover gaps (work, no decision needed)

Each is safe today: the proof stops, with a checkpoint.

1. **The other constructor of a call is not inferred.** From
   `~(CONSP (f ..))`, the prover does not conclude `(f ..) = none`, the
   remaining constructor. A theorem can be left with both
   `(not (= (f ..) none))` and `(= (f ..) none)` among its hypotheses.
   Example: `(implies (not (= (find k m) none)) (> (find-or-zero k m) 0))`.
   **Done** (d972f1c0). A fact that decides a constructor test of a call's value
   (`(CONSP (f ..))`, `(EQUAL (CAR (f ..)) 'tag)` or `(EQUAL (f ..) 'tag)`,
   either way) unfolds the predicate of the call's type, from its type
   lemma, at the call, and decides its cases by the facts
   (`call_ctor_rest` in `prover.rs`). When they exclude all constructors
   but a nullary one, the call is that one (`(EQUAL (f ..) NIL)`, or the
   tag); when they exclude all, the case is closed (`holds NIL`). This
   covers types with tags too. Spec cases `other-constructor-of-a-call` and
   `other-constructors-of-a-tagged-call` (`26-call-types.canon`, checked by
   mm0-c). Every benchmark at baseline.
2. **No re-simplification after arithmetic splits.** After a split, only
   facts that mention the split's subject are simplified again. Since
   2026-11-30, a split on a call's constructor also re-simplifies the facts
   about calls whose definition depends on it.
   - **Extending this to arithmetic splits** (`(< (ht l) (ht r))`) proved
     `merge-ordered` with `ordered-cons` as a rule (H16 in the plan). It also
     broke six theorems of `store-types` and doubled the store trial's time,
     so it was withdrawn. It needs a cheaper trigger.
   - **Related:** the hypotheses of a pushed clause are assumed in order, and
     are not rewritten against each other, as ACL2 rewrites each literal
     against all the others.

   **Done** (2026-11-30, 8c71c170). What `merge-ordered` lacked was not the arithmetic
   split but the split before it: in the case `xs = (cons a s)` the fact
   `(ordered xs)` was assumed while `s` was unknown, and `ordered` matches on
   `(cons a (cons b t))`, so it waits on `(CDR xs)`; the split on
   `(CONSP s)` did not simplify it again, since it does not contain `s`, and
   the later case `b < a` lost the contradiction with it. The trigger is now
   that narrow (`Prover::field_calls`): after a split on `(CONSP y)`, the facts
   with a call of a recursive def on an argument `x` of which `y` is a proper
   field (`(CDR x)`), when the def's own tests look at that field
   (`Prover::field_tests`). Not tag tests or arithmetic: with every call on an
   ancestor of the subject taken (the first try), `store-types` lost six
   theorems again (13 → 7) and the trial took twice as long, as the withdrawn
   change did. `merge-ordered` proves with `ordered-cons` a rule, and so do
   the ports `port-merge-proves` and `port-merge-with-measure-proves`, which
   no longer keep it with `:rule-classes nil`.
   The hypotheses are now rewritten against each other
   (`Prover::rewrite_hyps`): at the end of a case's chain of hypotheses, each
   literal but the last (a conjunction's conjuncts are literals of their own)
   is simplified again in the context without the facts its own hypothesis
   added, and the result is added when it is new. Literals of typing
   (`(INTEGERP x)`, `(p_List_Nat x)`) are left alone: rewritten they opened
   on constructors, adding literals that kept p60 (`14-lossy`) from being
   fertilized. `(implies (and (<= (ht (bin a b)) (+ 1 (ht r))) (< (ht a) (ht b))) ..)`
   now proves as it did with the hypotheses swapped (the T4 note in the plan).
   Lesson 05's `mem-rev` now proves its case `e = h` and stops at the other
   one; the lesson shows that checkpoint. Store trial time about the same
   (`require-store-proven`: 29.7 s user against 28.8 s before), `store-types` 13 of
   13. Cases `split-on-a-field-opens-a-deeper-match` and
   `hypotheses-rewritten-against-each-other` (12-hardening); the H23 case
   `pushed-clause-with-false-goal-keeps-its-literals` now uses
   `nodup-collect-once`, as merge-ordered proves.
3. **Group induction does not generalize.** **Done** (2026-11-30, 06fa0fa1). In a
   mutual group's induction, arguments the recursion does not recurse on
   stayed fixed in the hypotheses. ACL2's flag induction substitutes all of
   a call's arguments. A compiler pass whose recursion changes an
   environment needs this.
   - **Fix:** `Prover::induct_group` generalizes the variables of the
     theorems' calls at the positions some call of the group changes (an
     argument that is not a parameter of the caller, or in a def's call of
     itself not the same parameter: `Prover::group_changing`). Each
     theorem's conjunct is `A. T1 .. Tn holds p_i[u := T]`, its cases are
     proved at generic values, and each call's hypothesis is instantiated
     at the call's arguments, as the single-def induction already did
     (`gen_case`, `gen_inst`, shared with it). Spec:
     `mutual-theorems-generalize-a-changing-argument` (a pass that extends
     an environment under a binder).
4. **Mutual members cannot take `:measure`, and hints on a group's subgoals
   are E016.** `canon advise` does not know about groups. **Done** (3723f1c5)
   (2026-11-30), but for an induction following a group admitted by measures.
   - **`:measure` on members:** every member takes one or none (E001). The
     flag function is admitted with `Measure::Group`, `ACL2_COUNT (nfix (IF
     s1 e1 (IF s2 e2 .. en)))`, each member's measure at its parameters
     fixed by type, as a def's `:measure`; one obligation per call of a
     member, proved as a def's (`Prover::admit_group_expr`, the lemmas of the
     members' measure defproofs as rules). The members' equations are
     ordinary `_def` theorems. Such members have no structurally measured
     argument, so the opening rule counts their nested openings, and looks
     for guarded calls, over the whole group (`open_key`, `open_group`): ev
     and od called each other 32 deep before.
   - **Still open:** no induction follows a group admitted by measures: a
     group of theorems about one is E016, a single theorem has no
     induction candidate. It needs the flag induction on the measure
     (`meas_ind` on the flag function's tuple).
   - **Hints on subgoals:** a group theorem's `"Subgoal *1/k"` hints apply
     to that case when it is one of its own cases (`SubHints::member`), with
     the case's variables named as for one theorem; on another theorem's
     case they are W004.
   - **Advice:** `canon advise` finds a theorem inside a `(mutual ..)`
     form, puts lemmas before the group, and its trials prove the whole
     group (`Verifier` no longer skips group theorems). The suggestions
     themselves are those of one theorem's checkpoints (3.8 applies).
   - Spec: `mutual-member-measures` (and `-not-decreasing`, `-all-or-none`,
     `-no-group-induction`), `mutual-theorems-subgoal-hints`,
     `mutual-theorems-advise`.
5. **Admission: a recursive call in a test that governs another recursive
   call is rejected.** **Done** (2026-11-30, a6b32288). Example: an evaluator with fuel whose `seq` case
   matches on `(eval st c1 fuel)` to guard `(eval st1 c2 fuel)`. The
   workaround was a helper def that takes the first call's result as an
   argument.
   - **Fix:** a measure obligation leaves out the governing tests that hold a
     recursive call (the obligation is stronger without them; the call in
     the test has its own). The equation's proof (`prove_body`) rewrites a
     call inside another call's arguments first, then justifies the outer
     call at the rewritten arguments (its measure does not depend on them).
     An induction following such a def splits on a constructor test that
     holds a recursive call, as ACL2's induction machine does, its calls
     giving hypotheses in both cases; a Boolean test with calls (`(and (f a)
     (f b))`) still does not split. The simplifier now decides `(= (cons ..)
     tag)` false, so a call on a built value whose match has a nullary case
     first (`skip`) opens. Spec: `recursive-call-in-a-governing-test` (an
     induction theorem about the evaluator, `ev-noinc`, proves) and
     `-explicit-measure`.
   - **Still open:** `(>= (res (ev st c f) st) st)` stops at a case whose
     hypotheses `(not (< v2 st))`, `(not (< v3 v2))`, `(< v3 st)` are
     contradictory: the variables from destructor elimination of the
     results are not known to be numbers, so linear arithmetic does not
     combine them.
6. **No type lemma at an instance for recursive higher-order defs.** Example:
   `map` with a function argument. Non-recursive ones are typed through their
   body at the call.
   **Done** (2026-11-30, 7d8bb528): a call of a recursive def with function parameters
   at known functions (closed lambdas, lambdas capturing a theorem's
   variables, defs), met in a def's body or a theorem's statement, gets a
   type lemma at those functions (`typing::Typing::fun_lemma`): the function
   terms are in the statement, a captured value is a variable with its type
   as a hypothesis, and the induction following the def is closed by the
   typing walk, which types the function's result at the lambda by the
   closing step (calls inside a lambda get their lemmas first). The lemma is
   a type rule, and the walk uses it for a def built on such a call
   (`inc-all` over `map`). Spec cases `recursive-higher-order-at-a-lambda`
   and `recursive-higher-order-capture-and-nesting` (26-call-types).
7. **Coercions in linear arithmetic.** A goal holding `(FIX (pluses ..))` and a
   hypothesis holding `(pluses ..)` are different atoms, although `pluses`
   returns a Nat. This blocks the step-count lemma of the `Tm` evaluator with
   fuel (`bench/suggest/textbook/`). A cheap fix: drop `FIX` on calls whose
   type lemma says they return Nat.
   **Done** (e2e9ea26). `FIX`'s built-in rule (`FIX_num`) wants its argument a number;
   for a def's call, that now also holds by the call's type lemma (an
   integer: Nat or Int, `num_fact` in `prover.rs`), so `(FIX (pluses ..))`
   is `(pluses ..)` and the proof cites the type lemma. `pluses-small-step`
   of `bench/suggest/textbook/tm-fuel.canon` proves. The file's last theorem,
   `tm-small-big-eq`, still needs the lemma as `:rule-classes (:rewrite
   :linear)`: as a rewrite rule its left side `(+ 1 (pluses (tm-small-step
   s)))` never matches the hypotheses' `(pluses (tm-small-step ..))`. With
   that, the whole file proves under mm0-c. Spec case `fix-of-a-nat-call`
   (`27-arith-order.canon`). Every benchmark at baseline.
8. **Suggestions miss needed lemmas when the checkpoint does not show them.**
   About 15 of the 40 cases in `bench/suggest/` still fail. Most are
   IsaPlanner `take`/`drop`/`len` theorems. Nor can the engine propose a
   theorem generalization, such as `compile-correct` to `compile-append`, or
   an induction function such as `compile-ind`. Lesson 6 teaches both
   techniques by hand.
   - **Mostly done (2026-11-30, 20882c47).** The suggestions now add, after the
     others and with tests of their own, lemmas about terms the checkpoint
     does not show (`suggest.rs`, step 2b; cannon-lisp-core.md,
     Suggestions): the goal of a case generalized, its Nat arguments too,
     under a side condition against a measure (`take-all`, `drop-all`,
     `take-append-short`); the usual shapes of a lemma about two of the
     case's defs (`len-rev`, `len-drop`, `drop-append-short`,
     `zip-append-eq`, associativity); and, at the first checkpoint, the
     theorem with a constant argument freed, which gives `compile-append`
     from `compile-correct` and `rev-acc-append` from `rev-acc-rev`. A full
     check and `canon advise` try them with steps of their own. In full
     mode, 35 of the 40 cases' first suggestion now proves the theorem (was
     20) and 37 files prove (was 25); the advisor, 37 and 36 (was 22, 22).
     A normal check prints them after the others, so its numbers barely
     move (20 and 23).
   - **Still open:** `tm--tm-small-big-eq--step-shrinks` (what fails is a
     measure obligation, E030, which gets no suggestions); `types--keys-bal--app-assoc` (`append-assoc` is suggested
     and proves, but the theorem does not prove with it within a trial's
     50,000 steps); the port of `decode-encode`, whose first suggestion
     proves the theorem but not the file; the first suggestion of
     `filter-append`, `le-flip` and `count-insert` (their files prove in 2
     or 3 rounds). An induction function such as `compile-ind` is not
     suggested: `compile-append` comes `needs-proof`.
9. **Recursion through an alias cannot be written.** Example:
   `(deftype Tree leaf (node (kids Forest)))` with
   `(defalias Forest (List Tree))`. Each would be used before its definition.
   **Done** (2026-11-30, 9e05a029): a deftype defines, ahead of their forms, the
   aliases of its file that its fields mention and that are not defined yet
   (and those they mention), once the type itself is registered; the
   alias's own form then has nothing to do. An alias whose expansion
   mentions a later deftype of its file whose fields mention the alias
   waits for that deftype, which defines it. So both orders work, with
   parameters too. An alias is its expansion, so the logic sees only the
   nested type (`(node (kids (List Tree)))`) and nothing new is trusted.
   Anything else is as before: an alias used between its form and the
   deftype is used before its definition (E006), and a recursion through
   a third deftype is still refused. Spec cases `alias-recursion-*`
   (25-aliases).

## 4. Editor gaps (work, no decision needed)

- A kept form's error underline can shift when lines above it change only in
  comments or layout. Its `:at` is from the earlier text. Fix: positions
  relative to the form's start.
  **Done** (614f5387). The worker (`web/worker.js`) keeps the text each form was
  checked in, and moves a kept form's `:at` to the text now
  (`forms.js` `moveAt`): the same expression, found by its path of item
  indices from the top-level form, so that comments and layout inside the
  form may change too. `web/incremental-test.mjs` now compares a
  comment-only edit with a fresh check of the edited text, on a new case
  with errors found while proving; `web/errors-test.mjs` checks the
  underline on the page after such an edit.
- Errors found while proving (E020 from hints at proof time, E021, E030), and
  errors in `canon ask` queries, carry no `:at`. Errors in imported files are
  not underlined in the editor.
  **Done** (614f5387). An `(error ...)` found while checking an item now has an `:at`
  (`Program::place`, from the file's `Spans`, which the loaded file keeps):
  the hint's expression when it is known (a list is found by its items, so
  a copy of a hint kept with its theorem finds it), else the theorem's
  form; in an imported file `("lib.canon" LINE COL)`. A query's error is at
  its expression in the query's text, else at the query's start
  (`ask::ask_text`, used by `canon ask` and the editor's query box); the
  lessons, which evaluate a cell's expression as `(eval EXPR)`, show it in
  EXPR's own text (`forms.js` `atInExpression`; the walking tour's two
  quoted query errors now end in `:at`). E021
  and E030 are not printed as errors but as the gate's `(open NAME :code
  ..)` and the checkpoints; their shapes are left as they are (the guide
  fixes them, and the spec cases match them exactly), so they carry no
  `:at` in the CLI. In the editor an item that failed with no `:at` (a
  theorem the waterfall could not prove, a def whose measure item is open,
  an impl whose law is) has its name underlined, the gate's `f.measure.1`
  counting as `f`'s. An error in an imported file is shown on the
  `(import ..)` of that file (or the first import, for a file imported by
  an import). Spec cases `error-at-proof-time-*` and `error-at-query*`
  (`test/spec/23-errors.canon`); three cases whose proof-time errors now
  end in `:at` were updated.
- The lessons page does not show a level's earlier output when it is
  revisited.
  **Done** (9caa8b76). A level keeps its last run (the file checked, what canon
  printed, the values, the verdict) in memory and in localStorage (when
  under 200 KB), and shows it again when the level is revisited with its
  code unchanged, also after a reload; it is marked stale when the
  session before the level changed since. Its proof steps are not kept: a
  click on a marker asks to run the cell again. `web/lessons-test.mjs`
  checks it.
- The browser tests (`web/*-test.mjs` with a URL) are not in the gate. They
  need Playwright and a Chromium.
  **Done** (e00d816f). `test/browser-tests.sh` runs the five (errors, suggest, steps,
  page, lessons) against `web/serve.js` on a free port (`serve.js 0`),
  with Playwright found from `PLAYWRIGHT`/`PLAYWRIGHT_NODE`/`CHROMIUM` or
  a `playwright` launcher on PATH or in the Nix store (its Node, 20 or
  later, and its browsers); without them it prints `browser tests:
  skipped (..)` and passes. The gate runs it after the incremental test
  (about 45 s). `web/build.sh` keeps `web/vendor/codemirror.js` when
  `../../nqthm-repl` has no build (a worktree).

## Consequences

- Sections 1 and 2 stay open until the ADR's author decides. Section 1 decides
  whether the trusted base changes. Section 2 decides what `String` means in
  the logic.
- Sections 3 and 4 can be worked through in any order. Each fix comes with a
  spec case and must keep every benchmark at its baseline. A fix that wins
  theorems in one benchmark but loses any in another (as 3.2 did) is not
  taken.
- When a section is decided or done, update it here (Decision, or Done with
  the commit) rather than deleting it, as `docs/plans/0003-waterfall-plan.md`
  does.
