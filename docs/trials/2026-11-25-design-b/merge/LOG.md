# LOG
1. check: both props (induct (merge xs ys)). merge-occ proven; merge-ordered stuck on (ordered (cons (car xs) (merge (cdr xs) ys))), suggest empty. Report used car/cdr/consp, no :where.
2. check: generalized lemma ordered-cons-merge (a xs ys) by (induct (merge xs ys)): stuck, IH is at a fixed, goal needs a:=(car xs); ih can't be cited for merge (E022). suggest empty.
3. check: lb helper + lb-merge (cases) + ordered-cons (cases l) proven; merge-ordered with nested case + lb-merge instances stuck, goal false, hyps (ordered xs) opaque; suggest (cases xs)(cases ys) though already split
4. check: added instances (ordered-cons x xt) (ordered-cons y yt) in both cases -> SPEC-PROVEN
5. check --verdict: SPEC-PROVEN. audit: one A003 survivor (flip <= <), differs only on unordered xs (list 3 0 0)
