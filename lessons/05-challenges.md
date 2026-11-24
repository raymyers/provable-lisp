# Three challenges

### How this goes

These are the challenge problems that end the ACL2 tutorial. There is less
explanation from here on. For each problem you get a theorem; the prover
fails; and the lemmas are yours to find, by The Method:

1. Read the checkpoint.
2. Find the fact that would simplify it.
3. State that fact as a rule, and prove it the same way.
4. Try the theorem again.

Every exercise has an answer behind "Show an answer". The tutorial's advice is
not to look until you are truly stuck.

---

The functions. `member` and `subsetp` treat a list as a set. (In ACL2 these
and `append` are built in; here they are defined.)

```lisp run
(defun append (x y)
  (if (endp x)
      y
      (cons (car x) (append (cdr x) y))))

(defun rev (x)
  (if (endp x)
      nil
      (append (rev (cdr x)) (list (car x)))))

(defun member (e x)
  (cond ((endp x) nil)
        ((equal e (car x)) x)
        (t (member e (cdr x)))))

(defun subsetp (x y)
  (cond ((endp x) t)
        ((member (car x) y) (subsetp (cdr x) y))
        (t nil)))
```

---

### What member returns

Look again at `member` before you predict this one.

```lisp predict
(member 2 '(1 2 3))
```

:::after
`member` does not answer `t`. It returns the rest of the list from the place
where it found the element, and `nil` if it did not. Anything that is not
`nil` counts as true, so this works as a test. It will matter in the second
problem.
:::

---

## Problem 1: every list is a subset of itself

```lisp run expect=fail
(defthm subsetp-reflexive
  (subsetp x x))
```

:::after
The induction replaced `x` by `(cdr x)` everywhere, so the induction
hypothesis is `(subsetp (cdr x) (cdr x))`. What is left to prove is

```
(subsetp (cdr x) x)
```

The hypothesis and the goal differ only in the second argument: `(cdr x)`
against `x`.
:::

---

State the fact that bridges them, for any two lists `a` and `b`.

```lisp exercise goal=subsetp-cdr
(defthm subsetp-cdr
  (implies ???
           (subsetp a b)))
```

:::hint
If `a` is a subset of the *rest* of `b`, it is a subset of `b`:
`(subsetp a (cdr b))`.
:::

:::answer
(defthm subsetp-cdr
  (implies (subsetp a (cdr b))
           (subsetp a b)))
:::

:::after
This is the checkpoint, **generalized**: `(cdr x)` became `a` in one place and
`(cdr b)` in the other. A lemma that only mentioned `x` would be true and
would be no use to anything else.

You may have wanted the extra hypothesis `(consp b)`. It is not needed: when
`b` is not a cons, `(cdr b)` is `nil`, and only an empty `a` is a subset of
that. In this logic every function is total, and the rule with fewer
hypotheses fires more often.
:::

---

```lisp run
(defthm subsetp-reflexive
  (subsetp x x))
```

---

## Problem 2: reversing keeps duplicates

`dupsp` says whether some element occurs twice.

```lisp run
(defun dupsp (x)
  (if (endp x)
      nil
      (if (member (car x) (cdr x))
          t
          (dupsp (cdr x)))))
```

---

```lisp run expect=fail
(defthm dupsp-rev
  (equal (dupsp (rev x)) (dupsp x)))
```

:::after
Two checkpoints, and the same term in both:

```
(dupsp (append (rev (cdr x)) (cons (car x) nil)))
```

That is `dupsp` of a list with one element added at the end. Take the second
checkpoint first, where the element is *not* already in the list.
:::

---

Adding a new element at the end of `x` does not change whether `x` has
duplicates. Give the hypothesis.

```lisp exercise goal=dupsp-append
(defthm dupsp-append
  (implies ???
           (equal (dupsp (append x (list e)))
                  (dupsp x))))
```

:::hint
The element must not be there already: `(not (member e x))`.
:::

:::answer
(defthm dupsp-append
  (implies (not (member e x))
           (equal (dupsp (append x (list e)))
                  (dupsp x))))
:::

---

Back to the theorem.

```lisp run expect=fail
(defthm dupsp-rev
  (equal (dupsp (rev x)) (dupsp x)))
```

:::after
Both checkpoints are still there, unchanged. And the left-hand side of
`dupsp-append` matches the term in the second one exactly.
:::

---

### Why not?

```choice
`dupsp-append` matches, with `(rev (cdr x))` for its `x` and `(car x)` for its `e`. Why did it not fire?
( ) The checkpoint says `(cons (car x) nil)` and the rule says `(list e)` :: Those are the same term: `(list e)` is an abbreviation for `(cons e nil)`.
(x) It needs `(not (member (car x) (rev (cdr x))))`, and the checkpoint only knows `(not (member (car x) (cdr x)))` :: The hypothesis is about the *reversed* list. That an element of a list is an element of its reverse is obvious, and nobody has proved it.
( ) A rule with a hypothesis cannot be used inside an induction :: It can. The hypothesis has to be relieved, that is all.
```

:::after
The tutorial calls this the lesson of the problem. When a rule you just
proved changes nothing, ask what its hypothesis became after matching, and
whether the prover could have known that.
:::

---

### member-rev

So: an element is in `(rev x)` exactly when it is in `x`.

`member` returns a tail of the list, so `(member e (rev x))` and
`(member e x)` are not *equal*. They are true together and false together,
which is written with `iff`.

```lisp exercise expect=fail
(defthm member-rev
  (iff (member e (rev x))
       ???))
```

:::hint
`(member e x)`.
:::

:::answer
(defthm member-rev
  (iff (member e (rev x))
       (member e x)))
:::

:::after
Stated correctly, it fails. Each of the three checkpoints has a `member` of
an `append` in it, such as

```
(member e (append (rev (cdr x)) (cons (car x) nil)))
```

A lemma for the lemma: when is something a member of a join?
:::

---

An element is in a join when it is in one of the two lists.

```lisp exercise goal=member-append
(defthm member-append
  (iff (member e (append a b))
       ???))
```

:::hint
`(or (member e a) (member e b))`.
:::

:::answer
(defthm member-append
  (iff (member e (append a b))
       (or (member e a) (member e b))))
:::

:::after
A theorem that concludes with `iff` becomes a rule too, with one
restriction: it rewrites its left-hand side only where that term is used as
a **test** (in a hypothesis, under `not`, as the condition of an `if`). There
the exact value does not matter, only whether it is `nil`.
:::

---

Now the lemma that needed it.

```lisp run
(defthm member-rev
  (iff (member e (rev x))
       (member e x)))
```

---

And the theorem, for the third time.

```lisp run expect=fail
(defthm dupsp-rev
  (equal (dupsp (rev x)) (dupsp x)))
```

:::after
The second checkpoint is gone: `member-rev` relieved the hypothesis of
`dupsp-append`, and it fired. The first is left. This is the other case: the element added at the end *is* already in the
list. (Real ACL2 gets through this case by itself, with several more
inductions. Here it takes one more lemma, and the lemma is easy to see.)
:::

---

Adding at the end an element that is already there always makes a
duplicate.

```lisp exercise goal=dupsp-append-member
(defthm dupsp-append-member
  (implies ???
           (dupsp (append x (list e)))))
```

:::hint
`(member e x)`.
:::

:::answer
(defthm dupsp-append-member
  (implies (member e x)
           (dupsp (append x (list e)))))
:::

---

```lisp run
(defthm dupsp-rev
  (equal (dupsp (rev x)) (dupsp x)))
```

:::after
Four lemmas, and each came from a checkpoint:

- `dupsp-append` and `dupsp-append-member`, the two cases of adding at the
  end;
- `member-rev`, so that the first could fire;
- `member-append`, so that `member-rev` could be proved.
:::

---

## Problem 3: one copy of each

`collect-once` keeps one copy of each element of a list: the last one.

```lisp run
(defun collect-once (x)
  (if (endp x)
      nil
      (if (member (car x) (cdr x))
          (collect-once (cdr x))
          (cons (car x) (collect-once (cdr x))))))
```

---

### Predict

```lisp predict
(collect-once '(1 2 1 3 2))
```

---

### Nothing new

Two things should be true of it. First: it returns nothing that was not in
the list.

```lisp run
(defthm main-theorem-1-about-collect-once
  (subsetp (collect-once x) x))
```

:::after
Proved at once, but not unaided: it used `subsetp-cdr`, from the first
problem. The tutorial asks for each problem to be done in a fresh session,
and there this theorem fails until you discover `subsetp-cdr` again. Finding
the same lemma twice is how you learn which lemmas a set of functions always
needs.
:::

---

Second: the result has no duplicates.

```lisp run expect=fail
(defthm main-theorem-2-about-collect-once
  (not (dupsp (collect-once x))))
```

:::after
The checkpoint knows two things that cannot both be true. Something is in `(collect-once (cdr x))` that is not in `(cdr x)`. The prover
does not know that this is impossible.
:::

---

Say what the members of `(collect-once x)` are. No answer template this
time.

```lisp exercise goal=member-collect-once
(defthm member-collect-once
  ???)
```

:::hint
The same elements as `x`, and `member` is used as a test, so it is an `iff`:
`(iff (member e (collect-once x)) (member e x))`.
:::

:::answer
(defthm member-collect-once
  (iff (member e (collect-once x))
       (member e x)))
:::

---

```lisp run
(defthm main-theorem-2-about-collect-once
  (not (dupsp (collect-once x))))
```

---

### Is that everything?

The two theorems are proved. Are they a full specification of
`collect-once`?

```choice
Which of these functions also satisfies both theorems (a subset of `x`, with no duplicates)?
( ) `rev` :: `(rev x)` is a subset of `x`, but it has duplicates whenever `x` does.
(x) The function that always returns `nil` :: `nil` is a subset of every list and has no duplicates. So the two "main theorems" would be just as true of a function that throws everything away.
( ) The function that returns `x` unchanged :: A subset, yes. No duplicates, only when `x` had none.
```

:::after
The tutorial ends its problem on this point. A proof shows that the theorem
you wrote is true. It does not show that you wrote down everything you
meant.
:::

---

### Nothing lost

What is missing is the other direction: nothing is lost. State it and prove
it. This one is all yours.

```lisp exercise goal=collect-once-keeps-everything
(defthm collect-once-keeps-everything
  ???)
```

:::hint
Every element of `x` is in the result: `(subsetp x (collect-once x))`.
:::

:::answer
(defthm collect-once-keeps-everything
  (subsetp x (collect-once x)))
:::

:::after
That went through without a new lemma, because `member-collect-once` was
already a rule. The rules you prove for one theorem are still there for the
next.

The tutorial's fourth problem goes on from here to a loop with an
accumulator that computes the same thing, which takes about a dozen lemmas
by this same method.
:::
