# LOG (b-rle)

1. check: rle.canon (push + encode), both props `(induct)`. Both stuck E021; report shows car/cdr/consp terms (not Canon syntax), suggest only `(cases t)`. Plan: lemmas decode-push, runs-ok-push.
2. check: lemmas repeat-succ (auto), decode-push (use repeat-succ, cases rs), runs-ok-push (cases rs). decode-encode, repeat-succ, decode-push proven. runs-ok-push stuck on cons/x=item case; suggest (cases tail).
3. check: runs-ok-push with nested (case (cons (run n y) t) (cases t)). SPEC-PROVEN.
4. check --verdict: SPEC-PROVEN (verdict line). audit SPEC.canon: `(audit SPEC.canon)`, no findings.
