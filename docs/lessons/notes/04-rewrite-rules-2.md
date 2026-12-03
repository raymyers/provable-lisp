# 4. Rewrite rules, part 2: designing rules

Source: [introduction-to-rewrite-rules-part-2](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____INTRODUCTION-TO-REWRITE-RULES-PART-2).

## Normal forms

Rules should **canonicalize**: drive equivalent terms to one preferred shape so
that they become identical, as one multiplies out and collects terms in
algebra. The user chooses the normal forms. The page's example: both
`(cdr (nthcdr i x))` and `(nthcdr i (cdr x))` will turn up; decide which to
keep and prove the rule that rewrites the other into it.

Good users keep an implicit ordering and rewrite **heavy** terms to **lighter**
ones, which also prevents loops. Roughly: primitives (`if`, `equal`,
arithmetic) are lightest; non-recursive functions are expanded away; a
recursive function is heavier than the recursive functions it is defined with
(`rev` is heavier than `append`).

## Principles

- **Strengthen the formula.** Fewer hypotheses, a more general left-hand side,
  fewer free variables: the rule fires predictably.
- **Choose the conclusion.** Any hypothesis can be swapped with the conclusion
  by negating both. Two heuristics, which may conflict: make the conclusion an
  `equal` or `iff` with a heavy term on one side; or make it a
  non-propositional term containing all the variables of the hypotheses, so
  that nothing is left free.
- **Orient the conclusion.** For `(not lhs)` the right-hand side is `nil`. A
  conclusion that is not an `equal`, `iff` or `not` is itself the left-hand
  side, rewritten to `t`. If the lemma came from a checkpoint, its left-hand
  side should match a term in that checkpoint.
- **Mind the free variables.** The first hypothesis mentioning a free variable
  is the pattern used to guess it, matched against the goal's assumptions. So
  that hypothesis must be in normal form, and the most unusual one should come
  first: `(member (nthcdr v a) b)` before `(natp v)`.

## Choosing the left-hand side

- **One that occurs in a key checkpoint.** Rules written in anticipation risk
  left-hand sides that never arise.
- **No non-recursive functions in it**, since they will have been expanded
  before the rule is tried. The page's example: with `(sq x)` defined as
  `(* x x)`, a rule about `(+ (sq x) (sq y))` never matches, because the
  target has become `(+ (* a a) (* b b))`.
- **Or disable the non-recursive function** once its laws are proved, and
  reason with the laws.
- **Already in simplest form.** A left-hand side `(foo (car (cons x y)))`
  never matches: the target is `(foo a)` by the time the rule is tried.
- **Heavier than the right-hand side.** `(rev (append x y))` goes to
  `(append (rev y) (rev x))`: the heavy function is driven toward the
  variables and the light one lifted.
- **One way to say a thing.** `nth` can be expressed by `nthcdr` and not the
  reverse, so rewrite `(nth n x)` to `(car (nthcdr n x))` when both are in
  play.
- **Efficiency does not dictate terms.** Prove the efficient function equal to
  the simple one, as a rule that eliminates the efficient one, and reason
  about the simple one.

The page closes on why the effort pays: a "known" proof may be wrong in its
details, and the rule library is reused when the modelled artifact changes
(proof maintenance).

## For the lessons

- The compiler transcripts in this repository already follow several of these:
  `plus-opt` in `acl2-fold.lsp` is a non-recursive function that is disabled
  once its law `aval-plus-opt` is proved, and `clk+`, `cfg` and `mstep` are
  disabled in `acl2-imp-compiler.lsp` for the same reason.
- A good exercise pair: state `rev-append` in both orientations and say which
  is the rule; and the `sq` example, first failing, then with `sq` disabled.
  Both should be checked in this REPL before a lesson relies on them.
