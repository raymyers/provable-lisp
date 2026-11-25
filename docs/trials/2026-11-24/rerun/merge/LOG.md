# LOG
1. check: both props `(induct)`. Both stuck, case xs=(cons a s), goal still has (merge xs ys) unopened; merge-occ suggests (cases ys) (cases s); merge-ordered suggest empty.
2. check: induct (merge xs ys) + (case (cons a s) (cases ys)). Took >2 min (moved to background). merge-occ PROVEN. merge-ordered stuck; report shows internal names (v_p_dollar_t_merge_ordered, car/cdr/consp) not Canon names; goal (ordered (cons a (merge s ys))); suggest empty.
   (ask) test of lemma ordered-cons-merge passes. plan shows variable capture: property param `a` and merge's pattern var `a` printed identically -> `(ordered (cons a (cons a s)))`.
3. check (49s): lemma with (use (ih c s (cons d t)) (ih d (cons c s) t)). E022 "(cons c s) is not a strict subterm of xs" though induct follows merge (lexicographic). merge-ordered shown `open :code E022` rather than blocked.
4. check (49s): (ih d xs t) instead. E022 "xs is not a strict subterm of xs" -- ih check seems to ignore merge's lexicographic order despite guide saying measure-smaller args are allowed under (induct (f ...)).
5. check (0.8s): added :measure (+ (len xs) (len ys)) to merge. Measures proven, but every (induct (merge xs ys)) now fails: "bad induction hint (induct (i$t-ordered-cons-merge a xs ys))" / "bad induction hint (induct (merge xs ys))". merge-occ regressed to open. Reverted measure.
   (ask) tests of lb-merge, lb-weaken, ordered-lb, ordered-tail, ordered-cons-lb all pass.
6. check: lb lemmas + merge-ordered using 5 rewrite rules. Ran >15 min, 2.5GB RSS, no output; killed.
7. check (62s): merge-ordered todo. All 5 lemmas + merge-occ proven.
8. check (47s): explicit have chain. Stuck in a `have (ordered s)`: hyps ((not (< head2 head)) (not (ordered xs))) -- the property's implies-hypotheses are not available to `have`; report uses head/tail names, not my case names c/s.
9. check (52s): replaced haves with case-level (use instance...). Internal error: ":use: bad substitution ((car p$t-merge-ordered) (cdr (car p$t-merge-ordered)))".
10. check: step-le/step-gt lemmas (both test pass) + merge-ordered (use ordered-tail step-le step-gt)(induct ...). >8 min no output; killed.
11. check (58s): merge-ordered todo; step-le, step-gt and all others proven. So the hang is in merge-ordered's proof.
12. check: merge-ordered (use step-le step-gt)(induct ...). Killed by 5-min alarm, no output.
13. check (57s): haves as implications citing instances. Again ":use: bad substitution ((car p$t-merge-ordered) (car p$t-merge-ordered))". Hypothesis: lemma param named `xs` collides with goal var xs (encoded as car of a tuple).
14. check (58s): renamed lemma params (xs->zs/us/vs). Same bad substitution error. Not a name collision with lemma params.
15. check (59s): `?` in (cons d t) case: names c s d t honoured, goal shown unsimplified, no ih listed.
16. check (47s): haves with bare rule names. Haves pass; IH now used. Stuck: hyps ((not (< head2 head)) (ordered xs) (ordered ys) (ordered (merge tail ys))) goal (ordered (cons head (merge tail ys))); the step-le have's implication evidently not applied; suggest (cases tail).
17. check (54s): two ordered-tail haves then (auto step-le step-gt). bad substitution error again: bare rules fail in the main case goal (but worked inside haves).
18. check (48s): haves restated over xs/ys as implications. Haves pass but main goal stuck identically -- implication haves are not used by final auto.
19. check (48s): single have = whole goal using rules. Inside have no IH available; stuck on (ordered (cons head2 (merge xs tail2))); near-misses list nonsense ordered-tail instances.
20. check (102s): fuel lemma merge-ordered-fuel (induct f) with ih instances + step lemma instances (test passes). Stuck with ":message induction on (i$t-merge-ordered-fuel f xs ys) did not finish the proof. 0 checkpoints" -- no goal shown.
21. check: paren typo (E001), my fault.
22. check (48s): `?` in cons-cons case shows only the raw goal (no hyps from use); only that case reported.
