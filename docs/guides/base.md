# Base

Base is the standard library. Every Provable Lisp file sees it without an import. Its source is `src/lib/base.provable`, and `provable guide base` prints this page.

**Status:** implemented. Everything on this page works today. The other subguides add to Base, under their own pages, as they are implemented.

## Built-in types

| Type | Values | Notes |
| --- | --- | --- |
| `Nat` | `0`, `1`, ... | Unbounded. Subtraction truncates at 0. |
| `Int` | `-3`, `0`, `7`, ... | Unbounded. |
| `Bool` | `true`, `false` | |
| `String` | `"text"` | Literals and `=` only, for now. Proofs can use literals of characters with codes 0 to 255. |
| `Unit` | `unit` | |
| `(List A)` | `nil`, `(cons head tail)` | `(list 1 2 3)` builds one. |
| `(Maybe A)` | `none`, `(some value)` | What partial operations return. |
| `(IO A)` | | Actions; see `provable guide io`. |

The names in parentheses are the constructors' field names, which stuck reports use.

A numeric literal takes its type from where it is used, and is a `Nat` when nothing decides. So `(+ x -3)` is fine when `x` is an `Int`. There is no implicit conversion between `Nat` and `Int`. A def is written at one of the two.

## Operators

| Form | Type | Meaning |
| --- | --- | --- |
| `(+ a b ...)`, `(* a b ...)` | Nat or Int | |
| `(- a b)` | Nat or Int | At `Nat`, 0 when `b > a`. |
| `(/ a b)` | Nat or Int | Rounds toward negative infinity. `(/ a 0)` is 0. |
| `(% a b)` | Nat or Int | `a - b*(a/b)`. `(% a 0)` is `a`. |
| `(< a b)`, `(<= a b)`, `(> a b)`, `(>= a b)` | Bool | |
| `(= a b)` | Bool | Structural equality at every type. |
| `(and a ...)`, `(or a ...)`, `(not a)`, `(implies a b)` | Bool | |
| `(?? m d)` | A | The `x` of `(some x)`, else `d`. |
| `(size x)` | Nat | Counts constructors, at every type; numbers, Bools and strings count 0. |
| `(print x)` | `(IO Unit)` | Prints a value, or a string without quotes. Only in `IO` defs. |

The simplifier reasons about `+`, `-`, comparisons and multiplication by constants. A product of two unknowns, such as `(* x y)`, is an opaque term to the simplifier. So are `/` and `%`, even by a constant: `(< (% n 4) 4)` needs a lemma. Prove the facts you need about them once, by induction or from their defining equation, as defthms: each is a rule from then on.

## Definitions

```lisp
(defun len ((xs (List A))) Nat
  (match xs
    (nil 0)
    ((cons _ t) (+ 1 (len t)))))

(defun append ((xs (List A)) (ys (List A))) (List A)
  (match xs
    (nil ys)
    ((cons h t) (cons h (append t ys)))))

(defun all ((p (-> A Bool)) (xs (List A))) Bool
  (match xs
    (nil true)
    ((cons h t) (and (p h) (all p t)))))

(defun nth ((xs (List A)) (i Nat)) (Maybe A)
  (match xs
    (nil none)
    ((cons h t) (if (= i 0) (some h) (nth t (- i 1))))))
```

The checker proves facts about each def's result type by itself: `(len xs)` is a natural number, and `(append xs ys)` is a list of whatever `xs` and `ys` hold. So these never need lemmas.

Base has no properties yet. Facts such as `(= (len (append xs ys)) (+ (len xs) (len ys)))` are one-line lemmas: `(defthm len-append ((xs (List A)) (ys (List A))) (= (len (append xs ys)) (+ (len xs) (len ys))))`.

## Order

```lisp
(definterface (Order T)
  (le ((a T) (b T)) Bool)
  (defprop total ((a T) (b T)) (or (le a b) (le b a)))
  (defprop trans ((a T) (b T) (c T))
    (implies (and (le a b) (le b c)) (le a c))))

(defimpl NatOrder (Order Nat)
  (le ((a Nat) (b Nat)) Bool (<= a b)))
```

`NatOrder`'s obligations, `NatOrder.total` and `NatOrder.trans`, are proven by the waterfall. So `NatOrder` is the witness that keeps generic properties over `Order` from being `vacuous-risk`. For another type, write your own `defimpl`. Its obligations appear in the gate, and the waterfall proves them, with the theorems before the impl as rules.

`Order` gives `le` only. Strict comparison is `(not (O.le b a))`. With `total` that means `a` is strictly below `b`.

## Not in Base yet

- `Nat` ↔ `Int` conversions, and the fixed-width types `U8`, `U32` and `U64`: see `provable guide ints`.
- `(Array A)`: see `provable guide arrays`.
- `(Pair A B)` and `(par a b)`: see `provable guide par`.
- String operations, files and processes: see `provable guide io`.

Until then, write what you need as your own defs. Any def you write can be tested, proven and printed like Base's.
