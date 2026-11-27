# Rust cold-start trial: a compiler, 2026-11-27

**Question:** can a fresh agent prove a spec that needs a lemma the guide does not hand over?

**Spec** (`SPEC.canon`): arithmetic expressions (`num`, `var`, `add`), their value in an environment, a stack machine (`push`, `load`, `iadd`) and its `exec`; `compile` is declared, and `compile-correct` says running the compiled code pushes the expression's value, on any stack. The classic proof needs `exec` over appended programs, by an induction that generalizes the stack, and the induction hypotheses at the changed stack.

**Setup:** as the `2026-11-27-rust` trial: one fresh agent with only the guide, the spec and the Rust `canon` binary, outside the repository.

**Result:** SPEC-PROVEN with the kernel's verdict, in 2 checks.
- Check 1: an accumulator compiler, `(comp l (comp r (cons iadd acc)))`, rejected with E009 (nested recursion); `canon explain E009` gave the fix.
- Check 2: `compile` with `append`, the lemma `exec-append` by `(induct (exec p env st))`, and `compile-correct` by `(use exec-append) (induct e (case (add l r) (use (ih l env st) (ih r env (cons (value l env) st)))))`. Proven on the first try.
- `canon audit` found nothing.

**What the spec found before the trial.** Writing a reference proof first showed four prover gaps, fixed before the agent ran; the agent's proof stays open on the commit before them (0289196a):
- the type lemma of `value` (a `Nat`) failed for a type with three constructors: the facts that no tag matched were not split on;
- `append`'s type lemma held only at "a list", not at `(List Instr)`: such instances are now proved on demand;
- a recognizer did not decide a nullary constructor, `(p_Instr iadd)`: a tag was not known not to be a cons;
- the stuck report named the `add` case `(num n)`, taking the tag from a negated test.

## Findings

1. **E009 also rejects structural recursion with a nested call.** The guide mentioned nested recursion only for `:measure` defs. *Fixed in the guide (Termination). Accepting such defs, where each call's recursion argument still shrinks, would need induction hypotheses about the inner call's value: a design question.*
2. **The guide does not say directly** that cited `ih` instances, as hypotheses, rewrite terms the rules produce (through equalities among the hypotheses).
