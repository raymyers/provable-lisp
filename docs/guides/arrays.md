# Arrays

`provable guide arrays` prints this page.

**Status: planned, not implemented.** This page is a design for future work; don't write code that depends on it yet. `Array` is not a type yet (E002). This page is the contract for implementing it.

## The idea

An `(Array A)` is a list in the logic and a block of memory at runtime. Each array has a single owner, so a write can update it in place and no one can tell. Proofs are about the list, using Base's properties that relate each array operation to a list operation.

## Operations

| Form | Type | In the logic |
| --- | --- | --- |
| `(array n x)` | `(Array A)` | `n` copies of `x`. |
| `(array-from xs)` | `(Array A)` | The list `xs`. |
| `(to-list a)` | `(List A)` | The list. |
| `(alen a)` | `Nat` | `(len (to-list a))`. |
| `(aget a i)` | `(Maybe A)` | `(nth (to-list a) i)`, so `none` out of range. |
| `(aset a i v)` | `(Array A)` | The list with element `i` replaced. Out of range, `a` unchanged. |
| `(apush a v)` | `(Array A)` | `v` added at the end. |

Base also gets the list def that `aset` stands for, `(list-set xs i v)`: `xs` with element `i` replaced, or `xs` itself when `i` is out of range.

In the logic, `(Array A)` is the datatype `(arr (elems (List A)))`, and each operation is a def over it. So `=` is equality of the lists, values print as `(array-from (list ...))`, test generation works, and `(size a)` is one more than the list's size.

## Single owner

A write consumes the array it writes to. After `(aset a i v)`, `a` itself can't be used again. Only the result can. The usual style shadows the name:

```lisp
(defun fill ((a (Array Nat)) (i Nat) (v Nat)) (Array Nat)
  :measure (- (alen a) i)
  (if (>= i (alen a))
      a
      (let ((a (aset a i v)))
        (fill a (+ i 1) v))))
```

The rules, checked by the elaborator:

- `aset`, `apush`, and passing the array to a def whose parameter is an `Array`, are writes. Each consumes the variable.
- `aget`, `alen` and `to-list` are reads. A read must come before any write to the same variable, in evaluation order.
- A consumed variable can't be used again, in either branch of an `if` or `match` that follows.
- An array can't be stored inside another value, so ownership never has to be tracked through data. Store `(to-list a)` instead, and rebuild with `array-from`.

None of these rules matter to the logic, where arrays are values like any other. They only make the in-place runtime agree with the logic.

## Proving things about arrays

Base's theorems relate each operation to the list operation it stands for. Like any theorem, each is a rule the simplifier uses by itself:

```lisp
(defthm alen-def ((a (Array A))) (= (alen a) (len (to-list a))))
(defthm aget-def ((a (Array A)) (i Nat)) (= (aget a i) (nth (to-list a) i)))
(defthm aset-list ((a (Array A)) (i Nat) (v A))
  (= (to-list (aset a i v)) (list-set (to-list a) i v)))
(defthm apush-list ((a (Array A)) (v A))
  (= (to-list (apush a v)) (append (to-list a) (list v))))
(defthm array-from-list ((xs (List A))) (= (to-list (array-from xs)) xs))
(defthm alen-aset ((a (Array A)) (i Nat) (v A)) (= (alen (aset a i v)) (alen a)))
```

So `alen-def`, `aget-def` and `aset-list` turn an array goal into a list goal, and the lemmas you need are about lists. `alen-aset` keeps the length of a written array known: a loop over an index with `:measure (- (alen a) i)`, like `fill`, is admitted with it as a rule (a measure obligation's rules are the theorems before the def), and so is a proof that inducts along `(fill a i v)`:

```lisp
(defthm fill-alen ((a (Array Nat)) (i Nat) (v Nat))
  (= (alen (fill a i v)) (alen a))
  :hints (("Goal" :induct (fill a i v))))

(defthm fill-get ((a (Array Nat)) (i Nat) (j Nat) (v Nat))
  (implies (and (<= i j) (< j (alen a)))
           (= (aget (fill a i v) j) (some v))))
```

`fill-get` needs list lemmas: `nth` of a `list-set` at the same index and at another one. They are the kind of lemma a checkpoint's `:suggest` offers.

## In the kernel

Arrays add nothing to the kernel. They are an ordinary datatype with ordinary defs, and the in-place update exists only in the compiled program.
