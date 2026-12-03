# LOG

## Check 1
Wrote all lemmas (len-append, len-rev, append-nil, len-insort, count-append, count-insort, sorted-insort, filter-append, take-all, drop-all, take-append-short, drop-append-short) and proofs. p72/p74 had `(induct ... ?)` which is E020 (? must be inside a case).
Proven: p20 p52 p53 p73 p78 + most lemmas. Open: p72 p74 (E020), take-all, drop-all (stuck n=0 case, goal (= nil xs) with hyp (not (< n (len xs)))).
Note: `ask (plan take-all)` shows a single `(case _ ...)` whose :ih mentions `t`, which is not bound by any pattern -- confusing.

## Check 2
take-all/drop-all: added `(case _ :if (= n 0) (cases xs))`. p72/p74: plain induct with rules len-rev, take/drop-append-short, take/drop-all.
Proven: all but p72, p74. Open: p72, p74 stuck at i=0: near-miss take-all condition (not (< (len xs) (len (rev xs)))) -- condition needs len-rev, which conditions can't use (as guide says). Helpful near-miss.

## Check 3
p72/p74: i=0 case cites instances (len-rev xs) and (take-all/drop-all (len xs) (rev xs)) -- that closed i=0.
Open: p72, p74 now stuck at xs=(cons head tail), i>0: goal compares (take (+ 1 (len tail) (- 0 i)) (rev tail)) with (take (+ 1 (- (len tail) i)) (append ...)).
Note: the arithmetic in the report mixes forms: `(+ 1 (- (len tail) i))` reads like truncating Nat subtraction (which would be wrong for i = len tail + 1) but presumably is Int; confusing.

## Check 4
Check 3 left p72 stuck on (= (take (+ 1 (len tail) (- 0 i)) (rev tail)) (take (+ 1 (- (len tail) i)) (rev tail))): two arithmetically equal arguments in different normal forms, and auto doesn't equate them under `take` (no congruence modulo arithmetic). p74 reported `:looped (len-rev drop-all)`.
Changed approach: lemmas rev-drop: (rev (drop i xs)) = (take (len (drop i xs)) (rev xs)), rev-take: (rev (take i xs)) = (drop (len (drop i xs)) (rev xs)), len-drop; p72/p74 by rewriting with them.

Result: SPEC-PROVEN (all 7 properties and 15 lemmas proven).

## Check 5
`--verdict`: no changes. (verdict PROOF.canon SPEC-PROVEN).

## Notes
- Helped: near-misses naming the exact failed condition (take-all needing len-rev) pointed straight at citing instances.
- Misled: `ask (plan ...)` for take/drop-style defs (if before match) shows one `(case _ ...)` with an :ih over an unbound `t`; how to name the cons case had to be guessed from the guide's nested-cases paragraph ((case _ :if c (cases xs (case (cons h t) ...)))).
- Misled: `?` directly inside `induct` is E020 "expected (case pattern step ...), got ?"; the guide's step table doesn't say `?` must sit inside a case there. E020's explain page is generic.
- Confusing: stuck arithmetic shows Int-normalized terms like (+ 1 (len tail) (- 0 i)) next to (+ 1 (- (len tail) i)) with no marker of Int vs truncating Nat subtraction; auto failed to equate take of the two forms.
