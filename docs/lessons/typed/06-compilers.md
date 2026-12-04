# Compilers and accumulators

### A compiler

This lesson proves a compiler correct. The language is small: arithmetic
expressions with variables. The target is a stack machine. The theorem says
that running the compiled code leaves on the stack what evaluating the
expression gives.

The proof is a classic of the ACL2 books, and it teaches one idea: the
theorem you want is often **too weak to prove by induction**. You prove a
stronger one instead, with variables where the weak one has constants, and
the weak one follows.

(This is the Provable Lisp version, checked with `provable`. At the end the text
says what ACL2 needs for the same proof.)

---

## The language

### Variables

A state gives each variable a value. It is a list of entries, a name and a
`Nat`, and `lookup` finds the first entry with a given name. A variable with
no entry has no value: `lookup` returns a `Maybe`, and `none` means
"not found".

```lisp run
(deftype (Entry K V) (entry (key K) (val V)))

(defun lookup ((k K) (m (List (Entry K V)))) (Maybe V)
  (match m
    (nil none)
    ((cons (entry k2 v) rest) (if (= k k2) (some v) (lookup k rest)))))

(defalias State (List (Entry String Nat)))
```

---

### Expressions

An expression is a number, a variable, a sum or a difference. `eval-aexp`
gives its value in a state, or `none` if it uses a variable with no value.

`lift-maybe` applies an operator to two `Maybe` values, and gives `none` if
either is `none`. It takes the operator as an argument, so `plus-op` and
`minus-op` name `+` and `-` as functions.

```lisp run
(deftype AExp
  (num (n Nat))
  (id (name String))
  (plus (a AExp) (b AExp))
  (minus (a AExp) (b AExp)))

(defun lift-maybe ((op (-> A B C)) (a (Maybe A)) (b (Maybe B))) (Maybe C)
  (match a
    (none none)
    ((some x) (match b
                (none none)
                ((some y) (some (op x y)))))))

(defun plus-op ((a Nat) (b Nat)) Nat (+ a b))
(defun minus-op ((a Nat) (b Nat)) Nat (- a b))

(defun eval-aexp ((st State) (e AExp)) (Maybe Nat)
  (match e
    ((num n) (some n))
    ((id x) (lookup x st))
    ((plus a b) (lift-maybe plus-op (eval-aexp st a) (eval-aexp st b)))
    ((minus a b) (lift-maybe minus-op (eval-aexp st a) (eval-aexp st b)))))
```

---

### Predict an evaluation

`x` is 10. What is {=x - (2 + 1)=}?

```lisp predict
(eval-aexp (list (entry "x" 10)) (minus (id "x") (plus (num 2) (num 1))))
```

:::after
```lisp output
(some 7)
```
:::

---

### A missing variable

In the empty state `y` has no value.

```lisp predict
(eval-aexp nil (plus (id "y") (num 1)))
```

:::after
```lisp output
none
```
:::

---

## The machine

### A stack machine

The machine has a stack of numbers and runs a list of instructions:

- `(s-push n)` pushes `n`;
- `(s-load x)` pushes the value of the variable `x`;
- `s-plus` and `s-minus` pop two numbers and push their sum or difference.
  The top of the stack is the right operand.

When an instruction cannot run (a variable with no value, or fewer than two
numbers on the stack), the machine stops with the empty stack. When the
program ends, the result is the stack.

```lisp run
(deftype StackInst
  (s-push (n Nat))
  (s-load (name String))
  s-plus
  s-minus)

(defun eval-stack-inst ((st State) (stack (List Nat)) (prog (List StackInst))) (List Nat)
  (match prog
    (nil stack)
    ((cons inst rest)
     (match inst
       ((s-push n) (eval-stack-inst st (cons n stack) rest))
       ((s-load x) (match (lookup x st)
                     (none nil)
                     ((some n) (eval-stack-inst st (cons n stack) rest))))
       (s-plus (match stack
                 ((cons y (cons x s2)) (eval-stack-inst st (cons (+ x y) s2) rest))
                 (_ nil)))
       (s-minus (match stack
                  ((cons y (cons x s2)) (eval-stack-inst st (cons (- x y) s2) rest))
                  (_ nil)))))))
```

---

### Predict a run

The stack starts with 7 on it. The program pushes 2 and subtracts.

```lisp predict
(eval-stack-inst nil (list 7) (list (s-push 2) s-minus))
```

:::after
```lisp output
(list 5)
```

The 2 was on top, so it is the right operand: 7 - 2.
:::

---

### The compiler

`compile` turns an expression into code. A number or a variable is one
instruction. For `(plus a b)` the code computes `a`, then `b`, and then adds:
when `s-plus` runs, `b`'s value is on top and `a`'s is under it.

```lisp run
(defun compile ((e AExp)) (List StackInst)
  (match e
    ((num n) (list (s-push n)))
    ((id x) (list (s-load x)))
    ((plus a b) (append (compile a) (append (compile b) (list s-plus))))
    ((minus a b) (append (compile a) (append (compile b) (list s-minus))))))
```

---

### Predict the code

```lisp predict
(compile (minus (id "x") (plus (num 2) (num 1))))
```

:::after
```lisp output
(list (s-load "x") (s-push 2) (s-push 1) s-plus s-minus)
```
:::

---

### Run the code

Now run that code with `x` at 10, on the empty stack.

```lisp predict
(eval-stack-inst (list (entry "x" 10)) nil (compile (minus (id "x") (plus (num 2) (num 1)))))
```

:::after
```lisp output
(list 7)
```

The same 7 as `eval-aexp` gave, now alone on the stack.
:::

---

## Correctness

### First try

Here is the theorem. Run the code of `e` on the empty stack: if `e` has a
value, the stack ends up holding just that value; if not, the machine stops
with the empty stack.

```lisp run expect=fail
(defthm compile-correct ((st State) (e AExp))
  (= (eval-stack-inst st nil (compile e))
     (match (eval-aexp st e)
       (none nil)
       ((some n) (list n)))))
```

:::after
It is true, and it fails. The checkpoint that matters is the case of a sum:

```lisp output
(checkpoint compile-correct
  :goal-name "Subgoal *1/3'"
  :where ((e (plus a b))
          ((eval-aexp st a) (some value))
          ((eval-aexp st b) (some value2)))
  :hyps ((= (eval-stack-inst st nil (compile a))
            (if (= (eval-aexp st a) none) nil (cons value nil)))
         (= (eval-stack-inst st nil (compile b))
            (if (= (eval-aexp st b) none) nil (cons value2 nil))))
  :goal (= (eval-stack-inst st nil
             (append (compile a) (append (compile b) (cons s-plus nil))))
           (cons (+ value value2) nil))
  ...)
```

`value` and `value2` are the values of `a` and `b`. The hypotheses are the
theorem for `a` and for `b` (the `if` is the theorem's `match`, written out).
:::

---

### Read the hypotheses

```choice
The goal runs `(compile a)` and then more code. Why does the hypothesis about `(compile a)` not help?
( ) It is false :: It is the theorem itself, for `a`; it is as true as the theorem.
(x) It is about `(compile a)` alone, run to the end on the empty stack. In the goal, `(compile a)` is followed by `b`'s code and `s-plus`. :: The hypothesis says what the stack is when the program ends. In the goal the program does not end after `(compile a)`, and `b`'s code then runs on a stack that is not empty: it holds `a`'s value.
( ) The prover did not open `compile` far enough :: `compile` was opened: the goal has `(append (compile a) ...)`. It cannot open further, since `a` is a variable.
```

:::after
The induction hypotheses are instances of the theorem, and the theorem only
speaks of the **empty stack** and of code that is **the whole program**. The
proof needs to know what the code of `a` does on any stack, with any code
after it. No lemma about `append` or `eval-stack-inst` will fix that: the
theorem itself is too weak to be its own induction hypothesis.
:::

---

## Generalize

### A stronger theorem

The cure is to prove more. Replace the constants by variables:

- the empty stack `nil` becomes any stack `s`;
- the end of the program becomes any code `p` after the compiled code.

Running `(append (compile e) p)` on `s` should be the same as pushing `e`'s
value on `s` and running `p`. Complete the right-hand side. (It will not
prove yet; the next levels are about why.)

```lisp exercise goal=compile-append expect=fail
(defthm compile-append ((st State) (s (List Nat)) (e AExp) (p (List StackInst)))
  (= (eval-stack-inst st s (append (compile e) p))
     ???))
```

:::hint
When `e` has no value, the machine stops with `nil`. When it has the value
`n`, the rest is `(eval-stack-inst st (cons n s) p)`. Use a `match` on
`(eval-aexp st e)`, as in `compile-correct`.
:::

:::answer
(defthm compile-append ((st State) (s (List Nat)) (e AExp) (p (List StackInst)))
  (= (eval-stack-inst st s (append (compile e) p))
     (match (eval-aexp st e)
       (none nil)
       ((some n) (eval-stack-inst st (cons n s) p)))))
:::

:::after
With `s` as `nil` and `p` as `nil`, this is `compile-correct`. It fails,
and the checkpoint is the sum again:

```lisp output
(checkpoint compile-append
  :goal-name "Subgoal *1/3'"
  ...
  :goal (= (eval-stack-inst st s
             (append
               (append (compile a) (append (compile b) (cons s-plus nil)))
               p))
           (eval-stack-inst st (cons (+ value value2) s) p))
  ...)
```

Before thinking about the induction, use The Method on the goal. Is there a
combination of functions a simpler fact would remove? There is: an `append`
of an `append`.
:::

---

### append-assoc

The code of the sum is joined to `p` the wrong way round. State the fact that
regroups it, so that `(compile a)` comes first.

```lisp exercise goal=append-assoc
(defthm append-assoc ((x (List A)) (y (List A)) (z (List A)))
  ???)
```

:::hint
`(= (append (append x y) z) (append x (append y z)))`. The left grouping is
the one in the checkpoint.
:::

:::answer
(defthm append-assoc ((x (List A)) (y (List A)) (z (List A)))
  (= (append (append x y) z) (append x (append y z))))
:::

---

### Second try

Try the generalized theorem again.

```lisp run expect=fail
(defthm compile-append ((st State) (s (List Nat)) (e AExp) (p (List StackInst)))
  (= (eval-stack-inst st s (append (compile e) p))
     (match (eval-aexp st e)
       (none nil)
       ((some n) (eval-stack-inst st (cons n s) p)))))
```

:::after
The goal is in the right shape now, and it still fails:

```lisp output
(checkpoint compile-append
  :goal-name "Subgoal *1/3'"
  :where ((e (plus a b))
          ((eval-aexp st a) (some value))
          ((eval-aexp st b) (some value2)))
  :hyps ((= (eval-stack-inst st s (append (compile a) p))
            (if (= (eval-aexp st a) none)
                nil
                (eval-stack-inst st (cons value s) p)))
         (= (eval-stack-inst st s (append (compile b) p))
            (if (= (eval-aexp st b) none)
                nil
                (eval-stack-inst st (cons value2 s) p))))
  :goal (= (eval-stack-inst st s
             (append (compile a) (append (compile b) (cons s-plus p))))
           (eval-stack-inst st (cons (+ value value2) s) p))
  ...)
```

The theorem is strong enough now; the **induction** is not. The prover
inducted on `e`, and its hypotheses are the theorem for `a` and `b` with the
same `s` and `p` as the goal. But look at what the goal needs:

- `(compile a)` runs on `s`, followed by `(append (compile b) (cons s-plus p))`,
  not by `p`;
- `(compile b)` then runs on `(cons value s)`, `a`'s value pushed, followed by
  `(cons s-plus p)`.

The theorem is about any `s` and any `p`, so those instances are true. But
the induction the prover picked gave it only the instances with `s` and `p`
themselves.
:::

---

### Which instance?

```choice
Which instance of `compile-append` does the goal need for `b`?
( ) `s` as `s`, and `p` as `p` :: That is the one the prover has, and it is no use: in the goal, `b`'s code runs on a stack with `a`'s value on it, and is followed by `s-plus`.
(x) `s` as `(cons value s)`, and `p` as `(cons s-plus p)` :: When `b`'s code starts, `a`'s value is on the stack; when it ends, `s-plus` comes next.
( ) `s` as `nil`, and `p` as `nil` :: That is `compile-correct` for `b`, the weak theorem again.
```

---

## An induction of its own

### compile-ind

An `:induct` hint names a call, and the induction follows that call's
recursion (lesson 4). The recursion we need does not occur in the theorem,
so we write a function whose recursion **is** that induction: on `e`, with
`s` and `p` changing as the proof needs. It returns `true`; it is never run,
only used for its shape.

Each recursive call is one induction hypothesis. Fill in the stack and the
following code for each operand of `plus`. (`minus` is the same, with
`s-minus`.) For `a`'s value, `(?? (eval-aexp st a) 0)` is it when there is
one, and 0 when not; when there is not, the theorem is about `nil` anyway.

```lisp exercise goal=compile-append
(defun compile-ind ((st State) (e AExp) (s (List Nat)) (p (List StackInst))) Bool
  (match e
    ((num n) true)
    ((id x) true)
    ((plus a b) (and (compile-ind st a ??? ???)
                     (compile-ind st b ??? ???)))
    ((minus a b) (and (compile-ind st a s (append (compile b) (cons s-minus p)))
                      (compile-ind st b (cons (?? (eval-aexp st a) 0) s) (cons s-minus p))))))

(defthm compile-append ((st State) (s (List Nat)) (e AExp) (p (List StackInst)))
  (= (eval-stack-inst st s (append (compile e) p))
     (match (eval-aexp st e)
       (none nil)
       ((some n) (eval-stack-inst st (cons n s) p))))
  :hints (("Goal" :induct (compile-ind st e s p))))
```

:::hint
Copy the `minus` case, with `s-plus` for `s-minus`. For `a`: the same stack
`s`, followed by `b`'s code and the operator. For `b`: `a`'s value pushed,
followed by the operator.
:::

:::answer
(defun compile-ind ((st State) (e AExp) (s (List Nat)) (p (List StackInst))) Bool
  (match e
    ((num n) true)
    ((id x) true)
    ((plus a b) (and (compile-ind st a s (append (compile b) (cons s-plus p)))
                     (compile-ind st b (cons (?? (eval-aexp st a) 0) s) (cons s-plus p))))
    ((minus a b) (and (compile-ind st a s (append (compile b) (cons s-minus p)))
                      (compile-ind st b (cons (?? (eval-aexp st a) 0) s) (cons s-minus p))))))

(defthm compile-append ((st State) (s (List Nat)) (e AExp) (p (List StackInst)))
  (= (eval-stack-inst st s (append (compile e) p))
     (match (eval-aexp st e)
       (none nil)
       ((some n) (eval-stack-inst st (cons n s) p))))
  :hints (("Goal" :induct (compile-ind st e s p))))
:::

:::after
```lisp output
(proven compile-append :uses (append-assoc))
```

Proved. The hypothesis for `a` now runs `a`'s code with all the rest after
it, and the one for `b` starts from `a`'s value pushed: the two steps of the
goal.
:::

---

### Proved

And the theorem we wanted. It is the generalized one with `s` and `p` both
`nil`, and it needs no hint.

```lisp run
(defthm compile-correct ((st State) (e AExp))
  (= (eval-stack-inst st nil (compile e))
     (match (eval-aexp st e)
       (none nil)
       ((some n) (list n)))))
```

:::after
```lisp output
(proven compile-correct :uses (compile-append))
```

`compile-append` is a rule now, and the proof used it: the weak theorem is
the strong one with `s` and `p` both `nil`.
:::

---

### And in ACL2

ACL2 8.7, given the same functions, needs the same three things:

- `append-assoc`, the lemma The Method found;
- the generalized theorem, about any stack and any following code;
- the induction function and the `:induct` hint. Without the hint the
  generalized theorem fails there too, even with `append-assoc`, for the same
  reason: its own induction keeps the stack and the code fixed.

With them it proves, and `compile-correct` follows with no hint, as here.

Neither prover finds the generalization by itself. Provable Lisp (like ACL2)
generalizes a goal by replacing a **term** that occurs in it by a variable,
but `nil` here is a constant that stands for two different things, the empty
stack and the end of the program. Provable Lisp's suggestions for `compile-correct`
do propose `compile-append`: they free a constant argument, and test which
results of the right side then run the rest of the code. But the induction
it needs, `compile-ind`, is not suggested, and deciding what the stronger
theorem should say is still your part.

---

## Accumulators

### rev-acc

The stack was an **accumulator**: an argument that collects the result as
the function runs. Theorems about functions with accumulators usually need
the same step. Here is the smallest example: reversing a list by moving its
elements, one at a time, onto an accumulator.

```lisp run
(defun rev ((x (List A))) (List A)
  (match x
    (nil nil)
    ((cons h t) (append (rev t) (list h)))))

(defun rev-acc ((x (List A)) (acc (List A))) (List A)
  (match x
    (nil acc)
    ((cons h t) (rev-acc t (cons h acc)))))
```

---

### The weak theorem

Started with the empty accumulator, `rev-acc` reverses.

```lisp run expect=fail
(defthm rev-acc-rev ((x (List A)))
  (= (rev-acc x nil) (rev x)))
```

:::after
```lisp output
(checkpoint rev-acc-rev
  :goal-name "Subgoal *1/1'"
  :where ((x (cons h t)))
  :hyps ((= (rev-acc t nil) (rev t)))
  :goal (= (rev-acc t (cons h nil)) (append (rev t) (cons h nil)))
  ...)
```

The same trouble. The hypothesis is about the empty accumulator; the goal has
`(cons h nil)` in its place.
:::

---

### Your turn

Generalize: say what `rev-acc` gives for **any** accumulator.

```lisp exercise goal=rev-acc-append
(defthm rev-acc-append ((x (List A)) (acc (List A)))
  (= (rev-acc x acc) ???))
```

:::hint
The accumulator ends up after the reversed list: `(rev-acc (list 1 2) (list 9))`
is `(list 2 1 9)`.
:::

:::answer
(defthm rev-acc-append ((x (List A)) (acc (List A)))
  (= (rev-acc x acc) (append (rev x) acc)))
:::

:::after
```lisp output
(proven rev-acc-append :uses (append-assoc))
```

No hint this time. `rev-acc` itself changes `acc` in its recursive call, so
the induction the prover takes from it already gives the hypothesis for
`(cons h acc)`. (The checkpoint's suggestions list this lemma too: the
first checkpoint's frees the constant `nil`, as you did.)
:::

---

### rev-acc-rev, proved

```lisp run
(defthm rev-acc-rev ((x (List A)))
  (= (rev-acc x nil) (rev x)))
```

:::after
```lisp output
(proven rev-acc-rev :uses (... rev-acc-append ...))
```

When a theorem about a constant (an empty stack, an empty accumulator, the
end of a program) fails because its induction hypothesis is about that
constant:

1. Replace the constant by a variable, and say what happens for any value.
2. Check that the induction changes that variable as the recursion does. If
   it does not, write a function whose recursion does, and name it with
   `:induct`.
3. Prove the weak theorem as an instance of the strong one.
:::
