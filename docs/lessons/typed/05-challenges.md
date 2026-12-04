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

(This is the Provable Lisp version of the lesson, checked with `provable`. The
lemmas differ from ACL2's in places, because the checkpoints do; the text says
where.)

---

The functions. `mem` and `subsetp` treat a list as a set. (In ACL2, `member`,
`subsetp` and `append` are built in; here they are defined.)

```lisp run
(defun app ((x (List A)) (y (List A))) (List A)
  (match x
    (nil y)
    ((cons h t) (cons h (app t y)))))

(defun rev ((x (List A))) (List A)
  (match x
    (nil nil)
    ((cons h t) (app (rev t) (list h)))))

(defun mem ((e A) (x (List A))) Bool
  (match x
    (nil false)
    ((cons h t) (if (= e h) true (mem e t)))))

(defun subsetp ((x (List A)) (y (List A))) Bool
  (match x
    (nil true)
    ((cons h t) (if (mem h y) (subsetp t y) false))))
```

---

### What mem returns

```lisp predict
(mem 2 (list 1 2 3))
```

:::after
```lisp output
true
```

`mem` returns a `Bool`. (ACL2's `member` returns the rest of the list from
the place where it found the element, and `nil` if it did not, so its lemmas
are stated with `iff`. Here `=` does.)
:::

---

## Problem 1: every list is a subset of itself

```lisp run expect=fail
(defthm subsetp-reflexive ((x (List A)))
  (subsetp x x))
```

:::after
```lisp output
(checkpoint subsetp-reflexive
  :goal-name "Subgoal *1/2'"
  :where ((x (cons head tail)))
  :hyps ((subsetp tail tail))
  :goal (subsetp tail (cons head tail))
  ...)
```

The induction replaced `x` by `tail` everywhere, so the induction hypothesis
is `(subsetp tail tail)`. What is left to prove is
`(subsetp tail (cons head tail))`.

The hypothesis and the goal differ only in the second argument: `tail`
against `(cons head tail)`.
:::

---

State the fact that bridges them, for any lists `a` and `b` and any element
`e`.

```lisp exercise goal=subsetp-cons
(defthm subsetp-cons ((a (List A)) (b (List A)) (e A))
  (implies ???
           (subsetp a (cons e b))))
```

:::hint
If `a` is a subset of `b`, it is a subset of `b` with one more element in
front: `(subsetp a b)`.
:::

:::answer
(defthm subsetp-cons ((a (List A)) (b (List A)) (e A))
  (implies (subsetp a b)
           (subsetp a (cons e b))))
:::

:::after
This is the checkpoint, **generalized**: `tail` became `a` in one place and
`b` in the other, and `head` became `e`. A lemma that only mentioned `tail`
would be true and would be no use to anything else.

(ACL2's checkpoint is written with `(cdr x)` where this one has `tail`, and
its lemma is `subsetp-cdr`: `(implies (subsetp a (cdr b)) (subsetp a b))`.
Provable Lisp has no `cdr` on lists; the case names the parts instead.)
:::

---

```lisp run
(defthm subsetp-reflexive ((x (List A)))
  (subsetp x x))
```

---

## Problem 2: reversing keeps duplicates

`dupsp` says whether some element occurs twice.

```lisp run
(defun dupsp ((x (List A))) Bool
  (match x
    (nil false)
    ((cons h t) (if (mem h t) true (dupsp t)))))
```

---

```lisp run expect=fail
(defthm dupsp-rev ((x (List A)))
  (= (dupsp (rev x)) (dupsp x)))
```

:::after
```lisp output
(checkpoint dupsp-rev
  :goal-name "Subgoal *1/1'"
  :where ((x (cons h t)))
  :hyps ((= (dupsp (rev t)) (dupsp t)) (mem h t))
  :goal (dupsp (app (rev t) (cons h nil)))
  ...)
```

The term to look at is

```
(dupsp (app (rev t) (cons h nil)))
```

That is `dupsp` of a list with one element added at the end. (ACL2 prints two
checkpoints with this term, one where `h` is already in `t` and one where it
is not. Provable Lisp stops at the first case it cannot prove, the one where it is.)
:::

---

When does a list with one element added at the end have duplicates? State it
as a rule that gets rid of the `app`, with no hypothesis.

```lisp exercise goal=dupsp-app
(defthm dupsp-app ((x (List A)) (e A))
  (= (dupsp (app x (list e)))
     ???))
```

:::hint
Either the new element was already there, or the list had duplicates before:
`(or (mem e x) (dupsp x))`.
:::

:::answer
(defthm dupsp-app ((x (List A)) (e A))
  (= (dupsp (app x (list e)))
     (or (mem e x) (dupsp x))))
:::

:::after
```lisp output
(proven dupsp-app)
```

Proved with no lemma. Its induction on `x` leaves cases that simplification
cannot close, such as one with the hypotheses `(mem h t)` and
`(not (mem h (app t (cons e nil))))`, which contradict each other only if
you know what the members of a join are. The waterfall pushes each such case
and proves it by an induction of its own.

(The tutorial's answer is two lemmas with hypotheses, one for each case of
the checkpoint above. In Provable Lisp a rule's hypothesis is relieved without other
rules, so a rule with no hypothesis, which says what the term *is*, goes
further.)
:::

---

And the theorem, for the second time.

```lisp run expect=fail
(defthm dupsp-rev ((x (List A)))
  (= (dupsp (rev x)) (dupsp x)))
```

:::after
```lisp output
(checkpoint dupsp-rev
  :goal-name "Subgoal *1/1'"
  :where ((x (cons h t)))
  :hyps ((= (dupsp (rev t)) (dupsp t)) (mem h (rev t)) (not (mem h t)))
  :goal (dupsp t)
  ...)
```

`dupsp-app` fired: the `app` is gone, and the case split on its `or`. What
is left is two hypotheses that cannot both be true, if only the prover
knew one more fact.
:::

---

### mem-rev

```choice
Which fact would make the prover see that `(mem h (rev t))` and `(not (mem h t))` contradict each other?
( ) `(= (rev (rev t)) t)` :: True, but there is no `(rev (rev ..))` in the checkpoint for it to rewrite.
(x) `(= (mem e (rev x)) (mem e x))` :: An element is in the reverse exactly when it is in the list. As a rule it rewrites `(mem h (rev t))` to `(mem h t)`, and the two hypotheses then clash.
( ) `(= (dupsp (rev x)) (dupsp x))` :: That is the theorem being proved. A theorem is not a rule in its own proof.
```

---

```lisp exercise expect=fail
(defthm mem-rev ((e A) (x (List A)))
  (= (mem e (rev x))
     ???))
```

:::hint
`(mem e x)`.
:::

:::answer
(defthm mem-rev ((e A) (x (List A)))
  (= (mem e (rev x))
     (mem e x)))
:::

:::after
Stated correctly, it fails:

```lisp output
(checkpoint mem-rev
  :goal-name "Subgoal *1/1'"
  :where ((x (cons h t)))
  :hyps ((= (mem e (rev t)) (mem e t)) (not (= e h)))
  :goal (= (mem e (app (rev t) (cons h nil))) (mem e t))
  ...)
```

`e` is not `h`, so it is in `(app (rev t) (cons h nil))` exactly when it
is in `(rev t)`, which the hypothesis says is when it is in `t`. But the
prover does not know what the members of a join are. A lemma for the
lemma: when is something a member of a join?
:::

---

An element is in a join when it is in one of the two lists.

```lisp exercise goal=mem-app
(defthm mem-app ((e A) (a (List A)) (b (List A)))
  (= (mem e (app a b))
     ???))
```

:::hint
`(or (mem e a) (mem e b))`.
:::

:::answer
(defthm mem-app ((e A) (a (List A)) (b (List A)))
  (= (mem e (app a b))
     (or (mem e a) (mem e b))))
:::

---

Now the lemma that needed it.

```lisp run
(defthm mem-rev ((e A) (x (List A)))
  (= (mem e (rev x))
     (mem e x)))
```

:::after
```lisp output
(proven mem-rev :uses (mem-app))
```

(This is ACL2's order too: `member-rev` fails first, and its checkpoint asks
for `member-append`.)
:::

---

```lisp run
(defthm dupsp-rev ((x (List A)))
  (= (dupsp (rev x)) (dupsp x)))
```

:::after
```lisp output
(proven dupsp-rev :uses (dupsp-app mem-rev))
```

Three lemmas, and each came from a checkpoint:

- `dupsp-app`, adding at the end;
- `mem-rev`, so that the last case of `dupsp-rev` could close;
- `mem-app`, so that `mem-rev` could be proved.

(The tutorial's answer has four: two for adding at the end, with hypotheses,
and the two about members.)
:::

---

## Problem 3: one copy of each

`collect-once` keeps one copy of each element of a list: the last one.

```lisp run
(defun collect-once ((x (List A))) (List A)
  (match x
    (nil nil)
    ((cons h t)
     (if (mem h t)
         (collect-once t)
         (cons h (collect-once t))))))
```

---

### Predict

```lisp predict
(collect-once (list 1 2 1 3 2))
```

:::after
```lisp output
(list 1 3 2)
```
:::

---

### Nothing new

Two things should be true of it. First: it returns nothing that was not in
the list.

```lisp run
(defthm main-theorem-1-about-collect-once ((x (List A)))
  (subsetp (collect-once x) x))
```

:::after
```lisp output
(proven main-theorem-1-about-collect-once :uses (subsetp-reflexive))
```

Proved at once, but not unaided: it used `subsetp-reflexive`, from the first
problem. (In ACL2 it uses `subsetp-cdr`.) The tutorial asks for each problem
to be done in a fresh session, and there you would need the lemmas of the
first problem again.
Finding the same lemma twice is how you learn which lemmas a set of functions
always needs.
:::

---

Second: the result has no duplicates.

```lisp run expect=fail
(defthm main-theorem-2-about-collect-once ((x (List A)))
  (not (dupsp (collect-once x))))
```

:::after
```lisp output
(checkpoint main-theorem-2-about-collect-once
  :goal-name "Subgoal *1/1'"
  :where ((x (cons h t)))
  :hyps ((not (mem h t))
          (not (dupsp (collect-once t)))
          (mem h (collect-once t)))
  :goal false
  ...)
```

The goal is `false`: the case holds only because its hypotheses cannot all be
true. Read them: `h` is in `(collect-once t)` but not in `t`. ACL2's checkpoint
says the same in its own terms. The prover does not know that this is
impossible.
:::

---

Say what the members of `(collect-once x)` are. No answer template this
time.

```lisp exercise goal=mem-collect-once
(defthm mem-collect-once ((e A) (x (List A)))
  ???)
```

:::hint
The same elements as `x`: `(= (mem e (collect-once x)) (mem e x))`.
:::

:::answer
(defthm mem-collect-once ((e A) (x (List A)))
  (= (mem e (collect-once x))
     (mem e x)))
:::

---

```lisp run
(defthm main-theorem-2-about-collect-once ((x (List A)))
  (not (dupsp (collect-once x))))
```

:::after
```lisp output
(proven main-theorem-2-about-collect-once :uses (mem-collect-once))
```
:::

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
meant. (Provable Lisp's `provable audit` asks this question of a spec mechanically: see
the guide, "Checking the Spec".)
:::

---

### Nothing lost

What is missing is the other direction: nothing is lost. State it and prove
it. This one is all yours.

```lisp exercise goal=collect-once-keeps-everything
(defthm collect-once-keeps-everything ((x (List A)))
  ???)
```

:::hint
Every element of `x` is in the result: `(subsetp x (collect-once x))`.
:::

:::answer
(defthm collect-once-keeps-everything ((x (List A)))
  (subsetp x (collect-once x)))
:::

:::after
```lisp output
(proven collect-once-keeps-everything
  :uses (subsetp-cons subsetp-reflexive mem-collect-once))
```

That went through without a new lemma, because the rules were already there:
`mem-collect-once` from this problem, and `subsetp-cons` and
`subsetp-reflexive` from the first. The rules you prove for one theorem are
still there for the next.

The tutorial's fourth problem goes on from here to a loop with an
accumulator that computes the same thing, which takes about a dozen lemmas
by this same method.
:::
