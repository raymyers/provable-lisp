# LOG

1. `canon check PROOF.canon` — first attempt: bst.canon (insert/member with `<`/`>` split, equal returns t/true), four helper lemmas (all-lt-insert, all-gt-insert, all-lt-not-in, all-gt-not-in, each `(induct t)`), spec proofs by `(induct t)` with instance citations `(use (lemma x v l) ...)` in the node case. Tool: every item proven, SPEC-PROVEN. No stuck reports seen. The guide's own example `(use (all-lt-not-in x v l))` under Rules pointed straight at the needed lemma shape.
2. `canon check PROOF.canon --verdict` — same gate, plus `(verdict PROOF.canon SPEC-PROVEN)`.

Audit (`canon audit SPEC.canon`, run once at end): `(audit SPEC.canon)` — no survivors or flags.
