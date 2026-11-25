# LOG
1. check: initial code + (induct) for all three. insert-in proven; insert-bst stuck on (all-lt (insert x l) v), suggest (cases l); member-correct stuck on (not (in x r)) with (all-gt r v),(< x v), suggest (cases r). Suggestions not useful; need generalized lemmas.
2. check: added lemmas all-lt-insert, all-gt-insert (bare rules for insert-bst), all-gt-not-in, all-lt-not-in (cited as instances in the node case of member-correct, since b is hypothesis-only). All proven by (induct). SPEC-PROVEN.
3. check --verdict: SPEC-PROVEN, (verdict PROOF.canon SPEC-PROVEN).
4. audit SPEC.canon: printed just "(audit SPEC.canon)", no findings.
