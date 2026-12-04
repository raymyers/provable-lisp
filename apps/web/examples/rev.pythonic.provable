#lang provable-lisp :syntax pythonic
# rev-rev needs no helper lemma: the prover inducts, eliminates destructors,
# fertilizes with the induction hypothesis, generalizes and inducts again.
fun app(xs: List(A), ys: List(A)) -> List(A):
  match xs
  | nil: ys
  | cons(h, t): cons(h, app(t, ys))

fun rev(xs: List(A)) -> List(A):
  match xs
  | nil: nil
  | cons(h, t): app(rev(t), list(h))

thm rev_rev(xs: List(A)): rev(rev(xs)) = xs
