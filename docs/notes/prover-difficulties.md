# Provable Lisp prover: open difficulties (2026-11-27)

Where the Rust prover stands after the program-sized trial (`docs/trials/2026-11-27-store/`). On small pure specs and the IsaPlanner benchmark, fresh agents succeed quickly. On the AVL store, a fresh Provable Lisp agent took 52 minutes and 67 checks against ACL2's 12 minutes and 1 check; the first Provable Lisp run took 72 minutes. This note lists what still costs that time, most important first, with the evidence in the rerun's log (`docs/trials/2026-11-27-store/rerun/LOG.md`).

## 1. Type facts come from proof search

"`put` returns a `Tree`" is a theorem the prover finds by induction (`infer_type`, `infer_nonrec_types`, `type_instance` in `prover.rs`). When the search fails, nothing says so: every rule about a call of that def fails on its hidden type condition (a near-miss `true`, or no near-miss at all), and goals that need the type are stuck.

- The search has been patched three times (isolation from the citing proof, type lemmas of non-recursive helpers with holding, reopening type facts on `CONSP` facts, which had to be limited to helper type lemmas because elsewhere the facts grew too fast). Each patch fixed the cases at hand.
- In the rerun it still failed for recursive defs that call `bal` or a rotation on their recursive result (checks 20 to 51). One case traced to a pattern variable `rl` in a rotation clashing with one in a helper it calls.
- The agent's workarounds were fake recursion (`(if false (f ..) ..)`), node builders made recursive on a never-taken branch, and accessor defs instead of nested patterns.

**Proposed fix:** type lemmas from the typing derivation, not by search. Every def has passed the type checker, so the elaborator can emit a fixed-shape proof of its type lemma, one step per expression form (constructor, match, if, call of a def with a type lemma), that cannot fail for a well-typed def. ACL2 searches because it is untyped; Provable Lisp need not.

## 2. Crashes

- `index out of bounds: the len is 121 but the index is 121` at `kernel.rs:1061` (rerun checks 18 and 28): once from `provable check --only dblr.measure.1,dbll.measure.1,to-list-rotr`, once from a plain `ask (simp (mk l k v tip))` with a non-recursive `hgt`. Not yet reproduced or fixed.

## 3. Reports still show the encoding in places

- ~~`:rewrites` of a `:looped` report decodes terms without the case's field names: `(car (cdr (cdr (cdr (cdr (cdr l))))))` (check 53).~~ Fixed (plan M4.2): named by `shape_names`, with a `:where`.
- ~~Hypotheses about a call's parts print as accessors: `(consp (car (cdr (put k v l))))` (check 15).~~ Fixed (plan M4.2): the call gets a pattern in `:where`, `((put k v l) (node l2 k2 v2 r2))`.
- `?` printed `:where ((m (cons (entry k v) rest))) :goal (= (to-list (from-list m)) m)`, `m` not substituted (check 56).

## 4. Smaller gaps

- ~~An induction hypothesis of the form `(= term variable)` rewrote the variable into the term until "the simplifier recursed too deeply" (check 62; the agent restated the lemma with `(append xs nil)`).~~ Fixed (plan H3): the loop was the record eta in `equal_by_eta`, not the hypothesis.
- A `have` does not see an `ih` instance cited at the case level (check 63).
- An unfolding lemma for `rm-min` at `(bin h l k v r)`, proven by `auto`, did not fire when cited, with no near-miss (checks 66 and 67).
- ~~`provable check -o CERT` without `--verdict` writes nothing and says nothing (checks 24 and 25).~~ Fixed (plan H2).
- A rule whose argument is the literal `tip` reported the near-miss `true` (check 52), likely item 1 again.

## 5. Measurement notes

- Checks are not comparable between the systems: the ACL2 agent developed every lemma in free ACL2 sessions and ran its gate once. Wall time and success are the fair measures.
- `bench/store/goals.provable` holds the helper-heavy goals that motivated the lazy-helper work; Provable Lisp now proves them faster than ACL2. The rerun shows that those goals did not cover the type-fact failures above. A benchmark item for item 1 (a recursive def calling a rebalancing helper on its recursive result, with a rule about it) should be added before fixing it.
