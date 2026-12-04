# Parallel calls

`provable guide par` prints this page.

**Status: planned, not implemented.** This page is a design for future work; don't write code that depends on it yet. `par` is an unknown function today (E002), and Base has no `Pair` yet. This page is the contract for implementing them.

## `(par a b)`

`(par a b)` evaluates `a` and `b`, possibly at the same time, and returns both as a pair:

```lisp
(deftype (Pair A B) (pair (fst A) (snd B)))   ; in Base

(defun sum ((t (Tree Nat))) Nat
  (match t
    (leaf 0)
    ((node l v r)
     (match (par (sum l) (sum r))
       ((pair a b) (+ a v b))))))
```

**In the logic, `(par a b)` is `(pair a b)`.** Pure defs are total and have no effects, so the order of evaluation can't change a result. `par` is a promise about speed, not meaning. Everything you prove about the sequential program holds for the parallel one, and the simplifier rewrites `par` away before doing anything else. No proof ever mentions it.

Both arguments must be pure. An `IO` argument is E012, as anywhere in pure code. For concurrent actions, see `spawn` in `provable guide io`.

## Balancing work

The runtime has a fixed pool of workers, one per core. A `par` is a hint, and the runtime may run it sequentially when all workers are busy. So:

- **Split evenly.** Parallel speed-up comes from halves of similar cost. A tree that's a long list gets no speed-up from `par` on its children.
- **Stop splitting small work.** Below a few thousand steps, starting a parallel call costs more than it saves. Pass a depth, and call the sequential def once it runs out:

  ```lisp
  (defun psum ((t (Tree Nat)) (d Nat)) Nat
    (match t
      (leaf 0)
      ((node l v r)
       (if (= d 0)
           (tree-sum t)
           (match (par (psum l (- d 1)) (psum r (- d 1)))
             ((pair a b) (+ a v b)))))))
  ```

  `tree-sum` is the plain sequential sum. A depth of 4 gives up to 16 parallel calls. The spec still only says `(= (psum t d) (tree-sum t))`, and the proof is `(induct (psum t d))`. The depth doesn't matter to the logic.
- **Use data that splits cheaply.** Splitting a list in halves walks half of it before any parallel work starts. A tree is already split, and an array (`provable guide arrays`) can be split by index in constant time.

Base will have `(par-map f xs)`, which is `(map f xs)` in the logic and splits the list in halves at runtime.

## Evaluation limits

`provable run`, `provable ask '(eval ...)'` and testing use a step limit (E018). The limit counts every step on every worker, so a parallel program runs out where its sequential version would.

## In the kernel

Nothing. The elaborator replaces `par` with `pair` before the prover or the kernel see the term.
