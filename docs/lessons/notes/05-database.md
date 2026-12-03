# 5. The database: events and rule classes

Source: [introduction-to-the-database](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____INTRODUCTION-TO-THE-DATABASE).

The database (the **world**) is a global hint: it affects every proof. It is
changed by **events**.

## Events the page lists

- **`defun`**: adds the definitional axiom as a kind of unconditional rewrite
  rule, and may add rules about the type of the result and about induction.
  Admitting a recursive definition requires **measure theorems**: an ordinal
  measure of the arguments decreases in every recursive call. Guards, if
  declared, need guard theorems. `(declare (xargs ...))` supplies the measure,
  hints for these proofs, and the guard.
- **`defthm`**: a name, a formula, optional hints, optional rule classes.
- **`in-theory`**: enables and disables rules. A rule's name is a **rune**,
  such as `(:rewrite left-identity-of-foo . 2)`; a **theory** is a list of
  runes; the current theory is the enabled ones.
- **`include-book`**: loads a certified file of events. The usual ones are the
  arithmetic books, `arithmetic/top-with-meta` for simple arithmetic and
  `arithmetic-5/top` for non-linear terms, `expt`, `floor` and `mod`.
  `certify-book` certifies one's own.
- **`defconst`**, **`defmacro`**, **`defstobj`**, and history commands to
  inspect and undo.

## Rule classes

`:rule-classes` says what rules to make from a theorem; one formula can give
several, and `:corollary` lets the stored rule differ in shape from the
theorem as stated. The classes the page introduces:

- **`:rewrite`**, the default.
- **`:linear`**, for arithmetic inequalities. Its example: as a rewrite rule,
  `(<= (len (delete e x)) (len x))` matches only that inequality and so does
  not help with `(<= (len (delete e x)) (+ 1 (len x)))`; as a linear rule it
  is given to the linear arithmetic procedure.
- **`:equivalence`**, **`:congruence`**, **`:refinement`**, for rewriting with
  a relation other than equality. Its example: under `set-equal`, `(rev x)`
  can be replaced by `x` and `append` is commutative, wherever a congruence
  rule says `set-equal` arguments are interchangeable (such as the second
  argument of `member` used propositionally).
- **`:elim`**, for trading destructors for constructors, as the prover does
  for `car`/`cdr` and `cons`.
- **`:generalize`**, restricting the variables introduced by generalization.
- **`:induction`**, teaching the induction heuristic. For a single theorem an
  `:induct` hint is easier.

## For the lessons

Supported in this REPL: `defun` with `:measure`, `defthm` with
`:rule-classes nil` or the default, `in-theory` with `enable`, `disable` and
`e/d` on names or runes, `include-book` for the bundled FTY book, `defconst`,
`defmacro`.

Not supported: every rule class other than `:rewrite`, `:corollary`, the
arithmetic books (linear arithmetic is built in), `defstobj`, guards (ignored
with a warning), and all history commands.

So a lesson on this page can demonstrate events and enabling/disabling, and
has to present the other rule classes as reading. The `:linear` example is the
natural first one to support, since the linear arithmetic procedure exists
here already.
