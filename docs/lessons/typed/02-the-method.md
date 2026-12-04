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

This lesson goes around that loop: once as it comes, and then twice more by
hand, doing a step the prover can do by itself.

(This is the Provable Lisp version of the lesson, checked with `provable`. Where
Provable Lisp behaves differently from ACL2, the text says so.)

---

First the functions. `app` joins two lists, as in the first lesson, and `rev`
reverses one: it reverses the rest and puts the first element at the end.

```lisp run
(defun app ((x (List A)) (y (List A))) (List A)
  (match x
    (nil y)
    ((cons h t) (cons h (app t y)))))

(defun rev ((x (List A))) (List A)
  (match x
    (nil nil)
    ((cons h t) (app (rev t) (list h)))))
```

---

### Predict rev

```lisp predict
(rev (list 1 2 3))
```

:::after
```lisp output
(list 3 2 1)
```
:::

---

Here is the goal of the lesson. Reversing three times is the same as reversing
once.

Step 1 of The Method: just try it.

```lisp run expect=fail
(defthm triple-rev ((x (List A)))
  (= (rev (rev (rev x))) (rev x)))
```

:::after
It tried induction on `x` and got stuck in the case where `x` is a cons. The
checkpoint that matters is the one under the induction:

```lisp output
(checkpoint triple-rev
  :goal-name "Subgoal *1/1'"
  :where ((x (cons h t)))
  :hyps ((= (rev (rev (rev t))) (rev t)))
  :goal (= (rev (rev (app (rev t) (cons h nil))))
           (app (rev t) (cons h nil)))
  ...)
```

(The first checkpoint, `"Goal"`, is the theorem itself: simplification alone
did nothing to it.)

Read the checkpoint. Do not ask yet how to prove it. Ask a smaller question:
is there a **combination of functions** in it that a simpler fact would get
rid of?

On the left there is a `rev` applied to an `app`:

```
(rev (app (rev t) (cons h nil)))
```

Nothing the prover knows says what the reverse of a join is.
:::

---

### Which lemma?

```choice
Which fact would let the prover simplify `(rev (app a b))`?
( ) `(rev (app a b))` is `(app (rev a) (rev b))` :: Try it on `(list 1 2)` and `(list 3)`: the reverse of `(1 2 3)` is `(3 2 1)`, but this gives `(2 1 3)`. The first question about any lemma is whether it is true.
(x) `(rev (app a b))` is `(app (rev b) (rev a))` :: Reversing a join reverses each part and swaps them.
( ) `(rev (rev a))` is `a` :: That is a fine lemma, and the ACL2 authors give it as another way to do this problem. (In Provable Lisp it needs no hypothesis: every `(List A)` is a proper list, where in ACL2 it holds only for true lists.) But it does not mention `app`, which is what the checkpoint is stuck on.
```

---

### rev-app

Step 4: state it as a lemma. Complete the right-hand side and submit.

```lisp exercise goal=rev-app
(defthm rev-app ((a (List A)) (b (List A)))
  (= (rev (app a b))
     ???))
```

:::hint
Reverse each part, and swap them: `(app (rev b) (rev a))`.
:::

:::answer
(defthm rev-app ((a (List A)) (b (List A)))
  (= (rev (app a b))
     (app (rev b) (rev a))))
:::

:::after
```lisp output
(proven rev-app)
```

Proved, and with no lemma. This is where Provable Lisp and ACL2 part ways. In ACL2
this lemma **fails**: its induction on `a` leaves two goals that need facts of
their own, and one of them, {=(equal (rev b) (app (rev b) nil))=}, is false
there, because ACL2 is untyped and `b` need not be a list.

Provable Lisp did step 5 of The Method by itself. In each case of the induction that
simplification could not close, it replaced the terms common to both sides by
fresh variables (**generalization**), and proved the result as a lemma of its
own, by a second induction. Both of those lemmas are true here: every
`(List A)` ends in `nil`.

So that you can see what it found, the next levels take that step away from
the prover and do it by hand.
:::

---

### By hand

The hint `:do-not (generalize)` tells the prover not to generalize in this
proof. (Hints get their own lesson.) Run `rev-app` again with it.

```lisp run expect=fail
(defthm rev-app ((a (List A)) (b (List A)))
  (= (rev (app a b))
     (app (rev b) (rev a)))
  :hints (("Goal" :do-not (generalize))))
```

:::after
It fails, and the checkpoint is the case where `a` is empty:

```lisp output
(checkpoint rev-app
  :goal-name "Subgoal *1/2'"
  :hyps ((= a nil))
  :goal (= (rev b) (app (rev b) nil))
  ...)
```

The prover stops at the first case it cannot prove, so this is the only case
it shows. There is one combination here: an `app` whose second list is `nil`.
:::

---

### app-nil

State the fact about `(app x nil)` that this case needs.

```lisp exercise goal=app-nil
(defthm app-nil ((x (List A)))
  ???)
```

:::hint
Joining `nil` onto the end of a list changes nothing:
`(= (app x nil) x)`. In ACL2 this would need the hypothesis that `x` is a
true list; in Provable Lisp `x` is a `(List A)`, and that is enough.
:::

:::answer
(defthm app-nil ((x (List A)))
  (= (app x nil) x))
:::

---

### rev-app again

Step 6: go back. Do not reason from the old checkpoint: the prover now knows
more, so ask it afresh.

```lisp run expect=fail
(defthm rev-app ((a (List A)) (b (List A)))
  (= (rev (app a b))
     (app (rev b) (rev a)))
  :hints (("Goal" :do-not (generalize))))
```

:::after
The empty case is proved now, by the rule `app-nil`. The checkpoint is the
other case:

```lisp output
(checkpoint rev-app
  :goal-name "Subgoal *1/1'"
  :where ((a (cons h t)))
  :hyps ((= (rev (app t b)) (app (rev b) (rev t))))
  :goal (= (app (app (rev b) (rev t)) (cons h nil))
           (app (rev b) (app (rev t) (cons h nil))))
  ...)
```

Three things are joined, grouped one way on the left and the other way on the
right. You have seen this before.
:::

---

### A familiar shape

```choice
What is that checkpoint an instance of?
(x) Associativity of `app` :: `(app (app p q) r)` equals `(app p (app q r))`, with `(rev b)`, `(rev t)` and `(cons h nil)` for `p`, `q` and `r`.
( ) Commutativity of `app` :: The three pieces are in the same order on both sides. Only the grouping differs. (And `app` is not commutative.)
( ) The definition of `rev` :: `rev` has already been opened as far as it will go here. What is left is only about `app`.
```

:::after
In the first lesson this theorem was already there when it was needed. In a
fresh session it is not: the prover knows only the theorems proved before
this one.

This is also the second lemma the prover found for itself, two levels ago:
generalized, `(rev b)` and `(rev t)` became variables, and it proved
associativity by induction.
:::

---

So prove it. This is the lemma for the lemma.

```lisp exercise goal=associativity-of-app
(defthm associativity-of-app ((a (List A)) (b (List A)) (c (List A)))
  ???)
```

:::hint
`(= (app (app a b) c) (app a (app b c)))`. Write it in this direction: the
rule should turn the left grouping, which is what the checkpoint has, into the
right one.
:::

:::answer
(defthm associativity-of-app ((a (List A)) (b (List A)) (c (List A)))
  (= (app (app a b) c)
     (app a (app b c))))
:::

---

### rev-app, proved

Back to step 1 once more.

```lisp run
(defthm rev-app ((a (List A)) (b (List A)))
  (= (rev (app a b))
     (app (rev b) (rev a)))
  :hints (("Goal" :do-not (generalize))))
```

:::after
```lisp output
(proven rev-app :uses (app-nil associativity-of-app))
```

`:uses` names the rules the proof used: your two lemmas. Without the hint it
proves the same way now, since the rules are there before any
generalization is needed.
:::

---

And now the theorem we started with. Nothing about it has changed, only what
the prover knows.

```lisp run
(defthm triple-rev ((x (List A)))
  (= (rev (rev (rev x))) (rev x)))
```

:::after
```lisp output
(proven triple-rev :uses (rev-app))
```

That is The Method. You did not tell the prover *how* to prove anything. You
read what it was stuck on, and gave it facts:

- `app-nil` and `associativity-of-app`, needed by
- `rev-app`, needed by
- `triple-rev`.

The lemmas are now rules, and will be used in any later proof about `rev` and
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
