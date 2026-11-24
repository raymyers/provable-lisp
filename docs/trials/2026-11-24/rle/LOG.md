# LOG
1. check with code, no proofs: (see below)
1. check: rle.canon (push/encode), empty PROOF -> CRASH: TypeError "Do not know how to serialize a BigInt" in prover.js
2. check rle.canon (background) -> gate, both E031 open (works after maintainer fix)
3. check PROOF.canon rerun after BigInt fix -> both open E031, nothing false
4. (induct) on both -> stuck E021, odd: hyps (consp xs) (not (< h 0)), goal still mentions xs, no IH, suggest (cases xs)
5. lemmas decode-push/ok-push by (cases rs) -> both stuck; reports in car/cdr kernel form; repeat (+ 1 n) won't unfold (:because (call repeat)); ok-push needs split on tail, suggest ()
6. + repeat-succ (proven by auto), ok-push nested (cases t) -> decode-push near-miss on repeat-succ: condition is Nat-ness of run field (car (cdr (car rs))); ok-push still stuck, blocked ()
7. added (cases r) on the Run head in both -> no change at all, same stuck reports
8. nested pattern (case (cons (run n y) t) (use (repeat-succ n y))) -> accepted silently, no effect, near-miss vanished
9. field-explicit lemma decode-push-cons ((x n y Nat)(t)) -> proven by plain auto (repeat-succ unused!); decode-push via (use decode-push-cons)(cases rs) still stuck identically. Diagnosis: Run fields of a destructured list param are not known to be Nat
10. have (>= (head-count rs) 0) with helper def -> have itself fails: hyps show (< (car (cdr (car rs))) 0) not refuted; result-type fact of my def not available either. Decided to restructure code so proofs never destructure a Run from a list variable
11. restructured code (enc accumulator), 5 lemmas -> CRASH: TypeError Cannot read properties of undefined (reading 'length') at Session.isConst / resimpIHs (src/prover.js)
12-25. bisect: crash happens even with all proofs todo, and on check rle.canon alone -> admission of enc crashes
26-35. minimised crash: any recursive call that passes the pattern-bound list head as an argument, e.g. (defun enc ((xs (List Nat)) (c Nat)) (List Nat) (match xs (nil nil) ((cons h t) (cons c (enc t h))))) crashes check
36-40. narrower: crash needs a recursive call with a changed non-tail arg inside a cons, e.g. (cons 0 (enc t (+ h 1))); (enc t h) alone is fine
41. decode-push-r with (r Run) param -> proven by (cases r). 42. decode-push (cases rs (case (cons r t) (use (decode-push-r x r t)))) -> same stuck, r/t not bound. 43. ? in that case prints :hyps ((consp v-rs)) :goal (... rs ...) - case names not bound, var renamed v-rs
44. (induct (push x rs)) on non-recursive push -> 'bad induction hint (induct (c-push v-x v-rs))' (internal names leak). Redesigning encode as prefix-len/drop-prefix to avoid List Run destructuring.
45. new design, (induct) both -> no crash; both blocked on encode.measure.1 (E030 open)
46. (defproof encode.measure.1 (use len-drop-prefix)) -> still open E030, no stuck report. 47. (defproof encode.measure.1 ?) -> prints nothing; proof seems ignored
48. lemma len-drop-prefix (<= ...) :simp in rle.canon before encode -> proven, but encode.measure.1 still open
49. lemma restated as (< (len (drop-prefix x xs)) (+ 1 (len xs))) :simp -> still open, no stuck report
50. (defproof encode.measure.1 ?) in rle.canon -> ignored too. Also: (defproof nonexistent-thing ?) alone in a file -> gate SPEC-PROVEN, no error. Giving up on measure route; redesign with flat (List Nat) intermediate + structural recursion
51. flat design: decode-pushf proven by (cases fs (case (cons n t) (cases t))); decode-encodef (use decode-pushf)(induct) -> stuck with odd report again (hyps (consp xs) (not (< h 0)), goal in xs, no IH)
52. (induct xs) -> same, no IH. 53. ? in induct case -> :hyps ((consp v-xs)) :goal (... xs ...) : variable mismatch v-xs vs xs
54. renamed var xs->l: same; 55. use inside case: same
56. have of the decode-pushf instance with (use decode-pushf) -> have fails: rule didn't fire, pushf split instead; elements of (encodef (cdr l)) not known Nat; near-misses ()
57. (use (decode-pushf h (encodef t))) in induct case -> stuck, hyps include (not true) yet not closed; goal unsubstituted
58-60. probes t1-t4: decode-pushf does not fire even on exact instance t3 (pushf q param); t4 near-miss (len-app-nil true)
61-63. t5 (len-app-nil as bare rule) works; t6-t9: dec-pushf/decode-pushf as bare rule never fires even on alpha-identical statement t9; instance (use (dec-pushf y q)) works (t7 proven)
64. dec-encodef (induct (case (cons h t) (use (dec-pushf h (encodef t))))) -> stuck with hyps (... (not true)) yet not closed
65. step1: instance (dec-pushf h (encodef t)) -> hyps get (not true), no help; the output list of a def is not known to be List Nat
66-67. r3/t10, r4/t11: bare rules with Nat params fire fine. Conclusion: dec-pushf failed as a rule because non-recursive pushf/dec unfold first
68. probe: fuel-style enc (structural on a fuel list) admits, no crash. Switching to fuel design.
69. fuel design: pl-dp, len-dp proven by (induct); decode-enc stuck only in fuel=nil case (needs len xs = 0 -> xs nil), suggest ()
70. added (case nil (cases xs)) -> nil case closed; cons case: names h t bound to fuel's (car f)/ft, not xs's head/tail; no IH in hyps
71. ask plan decode-enc -> induction scheme wrong for nested match: IH at (enc ft xs) instead of (enc ft (dp h t)); '_' appears as a variable in goal
72. Nat fuel enc :measure n -> enc.measure.1 proven by auto; decode-enc (induct (enc n xs)) stuck only in n=0 case (needs xs nil). plan said :no-induction though explicit induct works
73. + (use (len0 xs)) -> n=0 case closed; cons case has NO IH in hyps
74. (case (cons h t) ...) under (induct (enc n xs)) -> E020 'needs an induction on a variable or a call that matches on one' (enc's body is an if). Reordering enc: match first
75. match-first enc -> E022 '(ih (- n 1) (dp h t)): (dp h t) is not a strict subterm of xs' although induct follows (enc n xs) whose measure is n
76. ask plan with match-first enc: IH is (enc n t) - induction scheme ignores the real recursive call (enc (- n 1) (dp h t))
77. retest crash repro (cons c (enc t h)) -> still crashes
78. probe P2: rules/instances at def output (dp 3 r) work fine (t12,t13 proven)
79. if-first Nat-fuel, (use (len0 xs) len-dp-le pl-dp) (induct (enc n xs)) -> no IH applied; goal shows (enc (+ -1 n) ...) - suspect IH at (- n 1) never matches normalized (+ -1 n)
80. list fuel + single match + hd/tl: plan IH is (enc ft xs) (wrong; real call is (enc ft (dp (hd xs) (tl xs)))). stuck goal (enc f xs) not unfolded though (consp f) - ft vs (cdr f) mismatch
81. explicit (use (ih ft (dp (hd xs) (tl xs)))) -> no change; goal still (enc f xs) unsubstituted
82. probe q1 (<= (len (enc f xs)) (len f)) by (induct (enc f xs)) -> stuck with hyp (not (= xs false)) - nil/false confusion?; f vs ft mismatch again
83. probes q3/q4/q5: nested-match def (q4) induction PROVEN (real IH correct, ask plan display wrong); (if (= xs nil) ...) variant q3 fails -> bug with (= xs nil) test. Back to nested-match list fuel.
84. nested-match list fuel, bare rules len-dp-le pl-dp -> IH not applied; its condition (<= (len (dp ..)) (len ft)) needs arithmetic in rule-condition discharge. Switching fuel condition to a Bool def fits
85. fits-dp stuck needing fits weakening (f vs (cdr f)); rethinking
86. passing pattern var to Nat or (list h) param in recursive call -> crash again (e2,e3)
87. fits-weak (implies (fits a (tl g)) (fits a g)) proven; fits-dp proven with it; decode-enc cons case now closes, only nil-fuel case left
88. + (case nil (cases xs)) -> decode-enc proven, decode-encode PROVEN
89. ok-enc with (use (hd-dp (hd xs) (tl xs))) + (cases (dp ..)) + (cases (tl f)) -> stuck in odd branch with hyp (< (car xs) 0), goal (enc f xs) not unfolded
90. ? inside nested cases -> prints internal names: :hyps ((consp v-f) (consp (c-dp (c-hd v-xs) (c-tl v-xs)))) with surface goal
91. ok-enc (use fits-dp hd-dp) (induct (enc f xs)) -> sane stuck, goal runs-ok (cons (run ..) (enc ft (dp ..))), suggest (cases ft)
92. (case (cons _ ft) (cases ft)) -> (consp ft) added but (enc ft ..) still not unfolded, suggest (cases ft) again (loop). Switching to ok-cons lemma with explicit ih citation via hd/tl names
93. hd-is (recursive form) + ok-cons + ok-enc -> CRASH (isConst/resimpIHs) again
94. bisect: ok-cons proof (with explicit ih citation) is the crash trigger
95. ok-cons without ih citation -> stuck exactly at the needed IH instance; suggest (cases ft)
96-99. ih citation variants: (ih k c ft (dp (hd xs) (tl xs))) and (ih (+ 1 k) c ft xs) no crash; any call term like (hd xs) or (pl ..) in a Nat position of ih -> CRASH
100. ok-cons with (r Run) param and ih at (run ...) term -> CRASH. New idea: lemma runs-ok-cons-enc needing no IH
101. runs-ok-cons-enc (equation, no IH needed) + ok-enc via rules -> SPEC-PROVEN
102. --verdict -> (verdict PROOF.canon SPEC-PROVEN)
103. audit SPEC.canon -> first run after PROOF existed: (error fits :code E011 "fits is already defined"); rerun: survivors hd, tl, fits, hd-is (proof-only / unused helpers)
104. removed unused hd/tl from rle.canon (moved tl into PROOF.canon) -> gate + verdict SPEC-PROVEN; audit survivors only fits, tl, hd-is (all PROOF.canon helpers, not code)
