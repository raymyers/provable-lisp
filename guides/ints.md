# Fixed-width integers

`canon guide ints` prints this page.

**Status: planned, not implemented.** This page is a design for future work; don't write code that depends on it yet. `U8`, `U32` and `U64` are unknown types today (E002), and so are the conversions below. This page is the contract for implementing them.

## The types

| Type | Values | Runtime |
| --- | --- | --- |
| `U8` | 0 to 255 | wasm `i32` |
| `U32` | 0 to 4294967295 | wasm `i32` |
| `U64` | 0 to 18446744073709551615 | wasm `i64` |

They are unsigned. A signed value is an `Int`, or a `U32`/`U64` that your code treats as two's complement.

A literal in a `U32` position is a `U32`, and one out of range is a type error, not a wraparound. So `(+ x 1)` at `U32` is fine, and `(+ x 4294967296)` is rejected.

## Operations

At a fixed-width type, `+`, `-` and `*` **wrap around**: the result is taken modulo 2^n. So at `U8`, `(- 0 1)` is 255 and `(+ 200 100)` is 44. That's unlike `Nat`, where `-` stops at 0. `/` and `%` follow Base's conventions: `(/ x 0)` is 0 and `(% x 0)` is `x`. Comparisons are unsigned.

| Form | Meaning |
| --- | --- |
| `(band a b)`, `(bor a b)`, `(bxor a b)` | Bitwise and, or, exclusive or. |
| `(bnot a)` | Every bit flipped: `2^n - 1 - a`. |
| `(shl a k)`, `(shr a k)` | Shifts by `k` bits, with `k` a `Nat`. Bits shifted out are lost, and shifting by `n` or more gives 0. |

## Conversions

Every conversion is explicit, and each one says what it does with values that don't fit:

| Form | From | Result |
| --- | --- | --- |
| `(nat x)` | `U8`, `U32`, `U64` | The same number, as a `Nat`. |
| `(nat i)` | `Int` | `i`, or 0 if `i` is negative. |
| `(int x)` | `Nat`, `U8`, `U32`, `U64` | The same number, as an `Int`. |
| `(u8 x)`, `(u32 x)`, `(u64 x)` | `Nat`, `Int`, or another width | `x` modulo 2^n. A negative `Int` wraps as two's complement, so `(u8 -1)` is 255. |
| `(u8? x)`, `(u32? x)`, `(u64? x)` | `Nat`, `Int` | `(some ...)` if `x` fits, else `none`. |

`nat` and `int` are the `Nat`/`Int` conversions that Base lacks today.

## In the logic

A `U32` is a `Nat` below 2^32. Each def taking one gets the hypothesis `(< (nat x) 4294967296)`, as a `Nat` parameter gets `(>= x 0)`. Each operation is defined by its meaning on `Nat`:

```lisp
(= (nat (+ a b)) (% (+ (nat a) (nat b)) 4294967296))   ; at U32
(= (nat (- a b)) (% (- (+ (nat a) 4294967296) (nat b)) 4294967296))
```

Each fixed-width operation is defined by its `Nat` form, so `auto` opens it like any non-recursive def. `auto` doesn't reason about `%` itself (see `canon guide base`), so Base also has the rule it needs whenever nothing wraps:

```lisp
(defprop mod-below ((x Nat) (m Nat)) (implies (< x m) (= (% x m) x)))
```

So the usual way to prove no overflow is to state the bound as a hypothesis and cite `mod-below`, whose condition the hypothesis closes:

```lisp
(defun add3 ((a U32) (b U32) (c U32)) U32 (+ a b c))

(defprop add3-exact ((a U32) (b U32) (c U32))
  (implies (< (+ (nat a) (nat b) (nat c)) 4294967296)
           (= (nat (add3 a b c)) (+ (nat a) (nat b) (nat c)))))
(defproof add3-exact (use mod-below))
```

`auto` treats `(* x y)` as opaque unless one side is a constant, so a bound on a product is your lemma.

The bitwise operations are defined bit by bit, so proofs that unfold them are slow. Base proves the common identities once:

| Identity | |
| --- | --- |
| `(= (nat (band x (- (shl 1 k) 1))) (% (nat x) (expt 2 k)))` | masking is modulo |
| `(= (nat (shr x k)) (/ (nat x) (expt 2 k)))` | shifting right is division |
| `(= (nat (shl x k)) (% (* (nat x) (expt 2 k)) (expt 2 w)))`, at width `w` | shifting left is multiplication, wrapped |
| `band`, `bor`, `bxor` commutative and associative; `(bxor x x)` is 0 | |

`(expt b k)`, `b` to the power `k` over `Nat`, is in Base with these. Prove what you need through these identities rather than unfolding the bits.

## In the kernel

Nothing new. The fixed-width types are `Nat` with range hypotheses, and their operations are defs over `Nat`, so the kernel's linear arithmetic handles their proofs.
