# LOG
1. check with empty PROOF.canon: both properties open E031, none false. (also eval encode ok; audit printed `(audit SPEC.canon)` with no findings)
2. check with (induct) on both: both stuck E021 in cons case; report shows push inlined as car/cdr/consp terms; suggest only (cases t).
3. added decode-push (cases rs) and ok-push (cases rs) lemmas: decode-push + decode-encode proven; ok-push stuck in x=item case on (runs-ok (cons (run (+ 1 count) item) tail)), suggest (cases tail).
4. ok-push: (cases rs (case (cons (run n y) t) (cases t))): all proven, SPEC-PROVEN.
5. --verdict: SPEC-PROVEN. audit again: no findings.
(side probe, not a check run) ask eval (car ...) / (consp ...) -> E002 unknown function: stuck report terms from run 2 are not valid Canon.
