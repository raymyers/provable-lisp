# LOG
1. check: code only, no proofs -> 3 open E031, nothing false
2. audit: survivor member (replace-branch then false) differs on non-bst tree
3. check: (induct) on all three -> insert-in proven; insert-bst, member-correct stuck E021 suggest (cases l)
4. check: lemmas insert-all-lt/gt, all-lt/gt-not-in all proven by (induct); insert-bst proven with (use ...); member-correct still stuck goal (member x l) with (bst l),(in x l) in hyps; IH apparently not applied
5. check: explicit (case (node l v r) (use (ih x l) (ih x r))) -> identical stuck report
6. check: ? inside case -> goal printed un-destructed: hyps ((consp v-t)) goal over t, no IH shown (looks buggy)
7. check: (induct t) -> same stuck but terms printed as car/cdr (kernel encoding leak), :suggest empty
8. check: have with (use (ih x l)) inside case -> E022 '(ih ...) is only available inside (induct ...)' though it is inside induct
9. check: ? with :if (< x v) -> goal again printed undestructed with v-x/v-t and car/cdr; E033 has no explain page
10. check: split into in-member / member-in lemmas -> both stuck; member-in hyps (not (< x v)) (not (< v x)) (not (= x v)) are contradictory over Nat yet E021
11. check t/a.canon: arith1 (x>=v & v>=x -> x=v) stuck E021 with no suggestion; m-in-node proven
12. check: member rewritten to test (= x v) first -> member-in proven; in-member still stuck, IH (bst l),(in x l) => (member x l) not applied
13. check: (induct t) + explicit (use (ih x l) (ih x r)) -> same stuck, car/cdr form, no suggestions
14. check t/b.canon: three reformulations im1/im2/im3 all stuck identically at (member x l)
15. check t/b.canon: (induct (in x t)), (induct (bst t)), (induct) -> all stuck same goal
16. check t/c.canon: micro tests; q4 with or-based mem2 + (induct t) proven -> IH with (bst l),(in x l) works for mem2 but not member
17. check t/d.canon: m3 (and-guarded or) also stuck; (cases (< x v)) in case stuck; have+ih again E022
18. check t/c.canon: q8 (mem2 + lemma use) proven, but W001 says hint unused while gate lists :uses (all-lt-not-in)
19. check t/d.canon: (have (member x l) (use (ih x l))) inside guarded case -> E022 again
20. check t/d.canon: (cases (in x l)) (cases (in x r)) in node case -> progress, now stuck where (in x r) & x<v needs all-gt-not-in (lemma has free var b / (not P) conclusion)
21. check t/d.canon: citing instances (all-lt-not-in x v l) (all-gt-not-in x v r) in node case -> q14, q15 proven
22. check: in-member proven via instance cites; member-correct (use in-member member-in) stuck, near-misses show odd condition (and (and true (not (< x 0))) true)
23. check: member-correct (use (in-member x t) (member-in x t)) -> SPEC-PROVEN
24. check --verdict: (see report)
25. audit after final code
