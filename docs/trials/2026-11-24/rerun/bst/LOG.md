# LOG
1. check: code + (induct) on all three. insert-in proven. insert-bst stuck on (all-lt (insert x l) v), suggest (cases l) (not useful; need lemma). member-correct stuck on (not (in x r)) under (all-gt r v) (< x v), suggest (cases r) (lemma needed).
2. check: added 4 :simp lemmas (all-lt/gt-insert, all-lt/gt-not-in), all proven by (induct). Spec props stuck identically; near-misses empty — :simp rules seemingly not applied to spec props.
3. check: added explicit (use ...) of the lemmas to insert-bst and member-correct -> SPEC-PROVEN.
4. check --verdict: SPEC-PROVEN. audit: (audit SPEC.canon), no findings. ask (rules all-lt) lists all-lt-insert as :simp.
5. check (experiment, reverted): copy of insert-bst as a PROOF.canon lemma, plain (induct), no use -> proven. So :simp lemmas from PROOF.canon apply to lemma proofs in PROOF.canon but not to proofs of SPEC.canon properties.
