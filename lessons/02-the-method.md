# The Method

### The Method

The prover usually fails on the first try. That is normal, and the failure is
useful: it prints **checkpoints**, and they show which fact is missing.

The ACL2 authors call the routine built on this **The Method**:

1. Give the prover the theorem.
2. It fails, and prints checkpoints.
3. Look at them and decide what known fact would help.
4. State that fact as a lemma.
5. Prove the lemma, by this same method.
6. Go back to step 1.

This lesson goes around that loop twice.

---

First the functions. `app` joins two lists, as in the first lesson, and `rev`
reverses one: it reverses the rest and puts the first element at the end.

```lisp run
(defun app (x y)
  (cond ((endp x) y)
        (t (cons (car x)
                 (app (cdr x) y)))))

(defun rev (x)
  (if (endp x)
      nil
      (app (rev (cdr x)) (list (car x)))))
```

---

### Predict rev

```lisp predict
(rev '(1 2 3))
```

---

Here is the goal of the lesson. Reversing three times is the same as reversing
once.

Step 1 of The Method: just try it.

```lisp run expect=fail
(defthm triple-rev
  (equal (rev (rev (rev x))) (rev x)))
```

:::after
It tried induction on `x` and got stuck in the case where `x` is a cons.

Read the checkpoint. Do not ask yet how to prove it. Ask a smaller question:
is there a **combination of functions** in it that a simpler fact would get
rid of?

On the left there is a `rev` applied to an `app`:

```
(rev (app (rev (cdr x)) (cons (car x) nil)))
```

Nothing the prover knows says what the reverse of a join is.
:::

---

### Which lemma?

```choice
Which fact would let the prover simplify `(rev (app a b))`?
( ) `(rev (app a b))` is `(app (rev a) (rev b))` :: Try it on `'(1 2)` and `'(3)`: the reverse of `(1 2 3)` is `(3 2 1)`, but this gives `(2 1 3)`. The first question about any lemma is whether it is true.
(x) `(rev (app a b))` is `(app (rev b) (rev a))` :: Reversing a join reverses each part and swaps them.
( ) `(rev (rev a))` is `a` :: That is a fine lemma, and the ACL2 authors give it as another way to do this problem. But it is only true when `a` is a proper list, and it does not mention `app`, which is what the checkpoint is stuck on.
```

---

### rev-app

Step 4: state it as a lemma. Complete the right-hand side and submit.

```lisp exercise expect=fail
(defthm rev-app
  (equal (rev (app a b))
         ???))
```

:::hint
Reverse each part, and swap them: `(app (rev b) (rev a))`.
:::

:::answer
(defthm rev-app
  (equal (rev (app a b))
         (app (rev b) (rev a))))
:::

:::after
If you stated it as above, it **failed too**. That is step 5: the lemma is
proved by the same method, so look at *its* checkpoint.

Three things are joined, grouped one way on the left and the other way on the
right. You have seen this before.
:::

---

### A familiar shape

```choice
What is that checkpoint an instance of?
(x) Associativity of `app` :: `(app (app p q) r)` equals `(app p (app q r))`, with `(rev b)`, `(rev (cdr a))` and `(cons (car a) nil)` for `p`, `q` and `r`.
( ) Commutativity of `app` :: The three pieces are in the same order on both sides. Only the grouping differs. (And `app` is not commutative.)
( ) The definition of `rev` :: `rev` has already been opened as far as it will go here. What is left is only about `app`.
```

:::after
In the first lesson this theorem was already there when it was needed. In a
fresh session it is not: the prover knows only what has been proved in *this*
session.
:::

---

So prove it. This is the lemma for the lemma.

```lisp exercise goal=associativity-of-app
(defthm associativity-of-app
  ???)
```

:::hint
`(equal (app (app a b) c) (app a (app b c)))`. Write it in this direction: the
rule should turn the left grouping, which is what the checkpoint has, into the
right one.
:::

:::answer
(defthm associativity-of-app
  (equal (app (app a b) c)
         (app a (app b c))))
:::

---

### rev-app again

Step 6 says to go back and try again. Do not reason from the old checkpoint:
the prover now knows more, so ask it afresh.

Run the lemma about `rev` and `app` again.

```lisp run
(defthm rev-app
  (equal (rev (app a b))
         (app (rev b) (rev a))))
```

:::after
The message shows the work it took: an induction on `a`, and inside it a second
induction for the case where `a` is empty, where it needed `(rev b)` to equal
`(app (rev b) nil)`. The prover found and proved that small fact by itself.
:::

---

And now the theorem we started with. Nothing about it has changed, only what
the prover knows.

```lisp run
(defthm triple-rev
  (equal (rev (rev (rev x))) (rev x)))
```

:::after
That is The Method. You did not tell the prover *how* to prove anything. You
read what it was stuck on, twice, and gave it two facts:

- `associativity-of-app`, needed by
- `rev-app`, needed by
- `triple-rev`.

Both lemmas are now rules, and will be used in any later proof about `rev` and
`app` without being asked for.
:::

---

### Which way round?

One last question, about how the lemma was written.

```choice
`rev-app` rewrites `(rev (app a b))` to `(app (rev b) (rev a))`. Why that direction, and not the reverse?
( ) The left-hand side must be the shorter one :: Here the left-hand side is the shorter one, but that is not the reason, and it is not a rule.
(x) It moves `rev` inward, toward the variables, and brings `app` to the outside :: `rev` is defined with `app`, so it is the "heavier" function. Pushing it inward leaves `app` on the outside, where the rules about `app` (such as associativity) can work on it. Written the other way, the rule would build up terms that nothing else knows how to handle.
( ) It makes no difference; an equation is an equation :: Logically, yes. But the prover uses it as a rule from left to right, and the two directions do very different things.
```

:::after
The questions to ask of a checkpoint, in order:

1. **Is it true?** If not, the theorem is wrong, or needs a hypothesis.
2. **Can it be simplified?** Look for a combination of functions that a
   simpler fact would remove.
3. **Is that fact already known?** If it is, find out why it was not used.
4. **If not, prove it**, as a rule, by The Method.
5. Only then: is this something to prove by induction, and is it general
   enough for that?

And after every lemma, start the main proof again.
:::
