# 2. Rewrite rules, part 1: what a rule is

Source: [introduction-to-rewrite-rules-part-1](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____INTRODUCTION-TO-REWRITE-RULES-PART-1).

## How a rule is used

The page's running example (quoted from it):

```lisp
(implies (and (natp i)
              (< i (len a)))
         (equal (put i v (append a b))
                (append (put i v a) b)))
```

- The rewriter looks for a target that **matches** the left-hand side,
  `(put i v (append a b))`; matching binds the rule's variables.
- It then **relieves the hypotheses**: each one, instantiated, must rewrite to
  true in the context of the target.
- If they all do, the rule **fires**: the target is replaced by the
  instantiated right-hand side, which is then rewritten further.
- Rules are tried from the most recently proved to the oldest.

## How a rule is made

- By proving the formula with `defthm`. With no `:rule-classes`, the result is
  a rewrite rule.
- Two mistakes the page warns about. Forgetting that every `defthm` adds a
  rule leads to tangles of rules or to looping. And a `defthm` only adds that
  one rule: the prover does not learn the formula's other consequences.
- "When you prove a theorem with `defthm` you are programming ACL2." A
  carelessly stated lemma is a careless program.

## Shapes and terms

- A rewrite rule comes from `(implies (and hyp1 ... hypk) (eqv lhs rhs))`
  where `eqv` is `equal` or `iff`. The left-hand side may not be a variable, a
  constant, an `if`, or a macro that expands to one of those (so not
  `(or p q)`).
- **Equality rule** / **propositional equivalence rule** (`iff`);
  **unconditional** (no hypotheses) / **conditional**.
- An `iff` rule is used only where the target occurs propositionally: as an
  argument of `and`, `or`, `not`, `implies`, `iff`, or as the test of an `if`.
- Only enabled rules are considered.

## Free variables

A variable in a hypothesis that is not in the left-hand side is **free**:
matching gives it no value, so the prover has to guess one from the
assumptions of the goal. The page's example: with `(member e x)` as a
hypothesis and `e` free, and the goal assuming `(member (car p) a)` and
`(member (cdr p) a)`, it will try `(car p)` and `(cdr p)` for `e` and nothing
else. The most predictable rules have no free variables.

## Loops and orientation

- Rules can loop: one set rewriting A to B and another B to A; even a single
  rule can.
- Commutativity is handled without looping: `(equal (+ x y) (+ y x))` is used
  to replace `(+ b a)` by `(+ a b)` but not the reverse (permutative rules are
  applied according to a term order).
- Logically equivalent formulas can make very different rules. Rearranging
  the propositional structure or swapping the sides of the equality changes
  nothing mathematically and everything operationally.

## For the lessons

- A lesson can show match, relieve, fire on one small rule, then show a rule
  that does not fire because a hypothesis cannot be relieved.
- In this REPL: conditional and unconditional `equal` rules work as described,
  and permutative rules are ordered. A theorem that is not an equation becomes
  a rule rewriting it to `t`. `iff` rules are used in tests (since 2026-11-22; see
  [08-challenges.md](08-challenges.md)), and free variables in hypotheses have
  not been tested.
