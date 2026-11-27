# LOG
1. check: first try with push helper; lemmas repeat-succ, decode-push (cases rs), runs-ok-push (cases rs). decode-encode, repeat-succ, decode-push proven. runs-ok-push stuck on (runs-ok (cons (run (+ 1 count) item) tail)); :suggest (cases tail) — looks right. Hyp shown as `(runs-ok rs)` rather than in terms of the pattern, slightly odd.
2. check: added (case (cons (run n y) t) (cases t)) inside (cases rs) per :suggest. All proven, SPEC-PROVEN.
3. check --verdict: SPEC-PROVEN, (verdict PROOF.canon SPEC-PROVEN). Audit: (audit SPEC.canon) with no findings.
