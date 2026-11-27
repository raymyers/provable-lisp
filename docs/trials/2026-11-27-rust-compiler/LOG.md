# LOG

1. check --verdict with an accumulator compiler `(comp l (comp r (cons iadd acc)))`, lemma exec-comp. Tool: E009 nested recursion, comp rejected. Clear and correct; the guide mentions nested recursion only under :measure obligations, so I didn't expect it for structural recursion.
2. check --verdict with `compile (add l r) = (append (compile l) (append (compile r) (list iadd)))`, lemma exec-append by `(induct (exec p env st))`, compile-correct by `(use exec-append) (induct e (case (add l r) (use (ih l env st) (ih r env (cons (value l env) st)))))`. Tool: both proven, SPEC-PROVEN, verdict SPEC-PROVEN.
