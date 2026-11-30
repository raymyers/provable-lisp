# ADR 0006: Known prover gaps, and the decisions they wait on

- Status: in progress (proposed 2026-11-30). Sections marked **Decision:
  pending** have not been decided. The others record gaps whose fix needs no
  decision, only work.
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
3. **Group induction does not generalize.** **Done** (2026-11-30). In a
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
   are E016.** `canon advise` does not know about groups. **Done**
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
   call is rejected.** **Done** (2026-11-30). Example: an evaluator with fuel whose `seq` case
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
7. **Coercions in linear arithmetic.** A goal holding `(FIX (pluses ..))` and a
   hypothesis holding `(pluses ..)` are different atoms, although `pluses`
   returns a Nat. This blocks the step-count lemma of the `Tm` evaluator with
   fuel (`bench/suggest/textbook/`). A cheap fix: drop `FIX` on calls whose
   type lemma says they return Nat.
8. **Suggestions miss needed lemmas when the checkpoint does not show them.**
   About 15 of the 40 cases in `bench/suggest/` still fail. Most are
   IsaPlanner `take`/`drop`/`len` theorems. Nor can the engine propose a
   theorem generalization, such as `compile-correct` to `compile-append`, or
   an induction function such as `compile-ind`. Lesson 6 teaches both
   techniques by hand.
9. **Recursion through an alias cannot be written.** Example:
   `(deftype Tree leaf (node (kids Forest)))` with
   `(defalias Forest (List Tree))`. Each would be used before its definition.

## 4. Editor gaps (work, no decision needed)

- A kept form's error underline can shift when lines above it change only in
  comments or layout. Its `:at` is from the earlier text. Fix: positions
  relative to the form's start.
- Errors found while proving (E020 from hints at proof time, E021, E030), and
  errors in `canon ask` queries, carry no `:at`. Errors in imported files are
  not underlined in the editor.
- The lessons page does not show a level's earlier output when it is
  revisited.
- The browser tests (`web/*-test.mjs` with a URL) are not in the gate. They
  need Playwright and a Chromium.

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
