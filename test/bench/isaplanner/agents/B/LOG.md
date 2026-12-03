# LOG

## Check 1
Changed: first full PROOF.canon. Lemmas zip-nil-right, len-append, len-rev, zip-append-eq; proofs for all six (induct on the list, cases on the second list, explicit ih instances).
Proven: p58, p82, p83, p84, all lemmas. Open: p57, p85.
Notes:
- p57 stuck with hyps `(< n 1)` (i.e. n = 0) and goal `(= (take m (cons head tail)) (take (- m n) (cons head tail)))`: auto knows n<1 arithmetically but does not substitute n=0 inside `take`'s argument. Suggest was empty.
- p85: my `have (= (len (rev t)) (len (rev yt)))` was stuck with no :hyps at all; the counterexample (t nil, yt (list 0)) shows the `implies` antecedent of the property is not a hypothesis inside `have`. Guide says have runs "under the current case's hypotheses", which made me expect it.

## Check 2
Changed: p57 cons case adds `(cases (= n 0) (case true (have (= (- m n) m))))`; p85's have restated as `(implies (= (len t) (len yt)) (= (len (rev t)) (len (rev yt))))`.
Proven: everything. SPEC-PROVEN.

## Check 3
Changed: nothing; ran with --verdict.
Result: (verdict PROOF.canon SPEC-PROVEN).

## Other notes
- `(plan p57)` printed a single case `(case _ ...)` with no :where and an ih guarded by `(not (= m 0))`, which did not show the n=0 / m=0 / nil / cons split; I ignored it and inducted on xs.
- Writing `(zip xs nil)` in a lemma worked with no type annotation; I first tried `(as nil (List Nat))`, which gave E002 "unknown function as". The guide does not say how to annotate a literal's type.
- The stuck reports for p57 and p85 both had `:suggest ()` or only case splits, so nothing pointed at the fix.
