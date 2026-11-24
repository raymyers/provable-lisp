# Hints

### What a hint is

Rules are global: once proved, a rule takes part in every later proof. A
**hint** is local. It is advice attached to one theorem, and it is gone when
that proof is over.

You are not expected to see in advance where a hint is needed. The time for
one is when a proof fails and you can see that what the prover already knows
*should* have been enough.

Hints are written after the formula:

```
(defthm name
  formula
  :hints (("Goal" hint ...)))
```

`"Goal"` is the name of the theorem's top goal. This lesson goes through the
five hints used most.

---

The usual functions.

```lisp run
(defun app (x y)
  (if (endp x)
      y
      (cons (car x) (app (cdr x) y))))

(defun rev (x)
  (if (endp x)
      nil
      (app (rev (cdr x)) (list (car x)))))

(defun tlp (x)
  (if (endp x)
      (equal x nil)
      (tlp (cdr x))))
```

---

## `:do-not-induct`

### Just look

This one forbids induction. It is used to *look*, more than to prove: it
shows what is left when the rules have done all they can, before induction
changes the goal into something harder to read.

```lisp run expect=fail
(defthm app-assoc-try
  (equal (app (app a b) c)
         (app a (app b c)))
  :hints (("Goal" :do-not-induct t)))
```

:::after
The checkpoint is the goal, unchanged. So no rule applies to it, and this
theorem really does need an induction.

When a proof fails after an induction you did not expect, run it again with
this hint. The checkpoint you get is usually the one to think about.
:::

---

## `:induct`

### A poor scheme

Left alone, the prover picks an induction by looking at the recursive
functions in the goal. An `:induct` hint picks for it: you give a call, and
the induction follows that call's recursion.

Here the hint says to induct the way `(app b c)` recurses, which is down `b`.

```lisp run
(defthm app-assoc-by-b
  (equal (app (app a b) c)
         (app a (app b c)))
  :rule-classes nil
  :hints (("Goal" :induct (app b c))))
```

:::after
It was proved, but read the message: after the induction on `b` it needed two
more inductions, both on `a`, to finish.

(`:rule-classes nil` proves the theorem without making it a rule, so that the
next level can prove the same thing again.)
:::

---

### Why poor?

```choice
Why was induction on `b` a poor choice for `(equal (app (app a b) c) (app a (app b c)))`?
( ) `b` occurs twice on each side :: Each of `a`, `b` and `c` occurs once on each side.
(x) `app` recurses on its first argument, and `b` is not the first argument of the outer calls :: Replacing `b` by a cons lets `(app b c)` take a step, but `(app a b)` and `(app a ...)` are stuck until something is known about `a`. With `a` as a cons, every `app` on the left can step.
( ) Induction on the middle variable is never allowed :: It is allowed, as you saw. It was only unhelpful.
```

---

### A good scheme

Give the hint that follows `a`.

```lisp exercise goal=app-assoc
(defthm app-assoc
  (equal (app (app a b) c)
         (app a (app b c)))
  :hints (("Goal" :induct ???)))
```

:::hint
Any call that recurses down `a` will do. The one already in the theorem is
`(app a b)`.
:::

:::answer
(defthm app-assoc
  (equal (app (app a b) c)
         (app a (app b c)))
  :hints (("Goal" :induct (app a b))))
:::

:::after
One induction, and no subgoals. This is also what the prover chooses with no
hint at all. The hint matters in proofs where its own choice is wrong, and
there the call you give is often a function written only to describe the
induction you want.
:::

---

## `:use`

### Two rules

Two more rules, for the next example. The second says that reversing twice
gives back the list, for a true list.

```lisp run
(defthm rev-app
  (equal (rev (app a b))
         (app (rev b) (rev a))))

(defthm rev-rev
  (implies (tlp x)
           (equal (rev (rev x)) x)))
```

---

### Rules alone

If two true lists have the same reverse, they are the same list. First, a
look at what the rules make of it.

```lisp run expect=fail
(defthm rev-injective-try
  (implies (and (tlp a)
                (tlp b)
                (equal (rev a) (rev b)))
           (equal a b))
  :hints (("Goal" :do-not-induct t)))
```

:::after
Nothing. `rev-rev` is the fact that matters, but as a rule it rewrites
`(rev (rev ...))`, and no such term occurs in this goal. There is nothing for
it to match.

The argument on paper is short: reverse both sides of `(rev a) = (rev b)`,
and use `rev-rev` on each. The prover will not think of reversing both sides.
You have to hand it the two facts.
:::

---

### Add the facts

A `:use` hint adds **instances of earlier theorems as hypotheses** of the
goal. Here: `rev-rev` with `a` for its `x`, and again with `b`.

```lisp run expect=fail
(defthm rev-injective-try-2
  (implies (and (tlp a)
                (tlp b)
                (equal (rev a) (rev b)))
           (equal a b))
  :hints (("Goal" :do-not-induct t
                  :use ((:instance rev-rev (x a))
                        (:instance rev-rev (x b))))))
```

:::after
The same checkpoint as before, and the two added hypotheses are not in it.
Something removed them.
:::

---

### Where did they go?

```choice
The hint added the hypothesis `(implies (tlp a) (equal (rev (rev a)) a))`. What happened to it?
(x) The rule `rev-rev` rewrote it to `t` :: The hypothesis contains `(rev (rev a))`, which is exactly what the rule rewrites, to `a`. That leaves `(equal a a)`: true, and useless. The rule destroyed its own instance.
( ) `:use` and `:do-not-induct` cannot be combined :: They can; the next level does.
( ) The instance was wrong: `rev-rev` has no variable `a` :: `(x a)` says to put `a` in place of the theorem's `x`, which is what was wanted.
```

:::after
The ACL2 documentation warns about exactly this. A theorem you `:use` is
usually also an enabled rule, and the first thing the simplifier does with
the new hypothesis is rewrite it with that rule.
:::

---

## `:in-theory`

So turn the rule off, for this proof only. `:in-theory (disable rev-rev)`
does that. Add it to the hint.

```lisp exercise goal=rev-injective
(defthm rev-injective
  (implies (and (tlp a)
                (tlp b)
                (equal (rev a) (rev b)))
           (equal a b))
  :hints (("Goal" :do-not-induct t
                  :use ((:instance rev-rev (x a))
                        (:instance rev-rev (x b))))))
```

:::hint
Inside the `("Goal" ...)` list, after the `:use`, add
`:in-theory (disable rev-rev)`.
:::

:::answer
(defthm rev-injective
  (implies (and (tlp a)
                (tlp b)
                (equal (rev a) (rev b)))
           (equal a b))
  :hints (("Goal" :do-not-induct t
                  :use ((:instance rev-rev (x a))
                        (:instance rev-rev (x b)))
                  :in-theory (disable rev-rev))))
:::

:::after
With the rule out of the way the two instances survive, and substituting
`(rev b)` for `(rev a)` in the first one finishes the proof.

`:use` together with `:in-theory (disable ...)` of the same theorem is a
pair you will write often.
:::

---

### Still a rule

The hint's theory lasted for that one proof. Check that `rev-rev` is a rule
again.

```lisp run
(defthm rev-rev-rev
  (implies (tlp x)
           (equal (rev (rev (rev x))) (rev x)))
  :hints (("Goal" :do-not-induct t)))
```

:::after
Proved by rewriting, with `rev-rev`. (The global form, which does last, is
the event `(in-theory (disable rev-rev))`. The last lesson used it on `rot`.)
:::

---

## `:expand`

### A closed definition

The last hint works on definitions. Suppose `app` is disabled, as one does
once enough rules about a function have been proved.

```lisp run expect=fail
(in-theory (disable app))

(defthm len-app-step-try
  (implies (consp x)
           (equal (len (app x y))
                  (+ 1 (len (app (cdr x) y)))))
  :hints (("Goal" :do-not-induct t)))
```

:::after
`(in-theory ...)` was accepted. The theorem failed: it is one step of `app`'s
definition, and the prover may not take that step.
:::

---

An `:expand` hint names a call to open, once, whatever the theory says.

```lisp exercise goal=len-app-step
(defthm len-app-step
  (implies (consp x)
           (equal (len (app x y))
                  (+ 1 (len (app (cdr x) y)))))
  :hints (("Goal" :do-not-induct t
                  :expand (???))))
```

:::hint
The call to open is the one on the left-hand side: `(app x y)`. So the hint
reads `:expand ((app x y))`, a list of calls with one call in it.
:::

:::answer
(defthm len-app-step
  (implies (consp x)
           (equal (len (app x y))
                  (+ 1 (len (app (cdr x) y)))))
  :hints (("Goal" :do-not-induct t
                  :expand ((app x y)))))
:::

:::after
In ACL2 this hint is needed more often than here, and with the function
enabled: its simplifier is cautious about opening a recursive call when it
cannot see that doing so helps, and `:expand` overrules it.
:::

---

### Rule or hint?

```choice
A proof fails. The checkpoint contains a term that a rule you proved earlier should have rewritten, and did not. What do you try first?
( ) A `:use` hint with that rule :: It may get this one proof through, but the rule will fail the same way in the next proof.
(x) Find out why the rule did not fire, and fix that :: Usually a hypothesis could not be relieved (prove the missing lemma), or the term is not in the form of the rule's left-hand side (restate the rule). A repaired rule keeps working; a hint has to be written again each time.
( ) An `:in-theory` hint that enables everything :: Rules are enabled unless you disabled them, so this changes nothing.
```

:::after
The hints of this lesson:

- `:do-not-induct t` shows what rewriting alone leaves.
- `:induct (f ...)` chooses the induction, by naming a call to follow.
- `:use ((:instance thm (v term) ...))` adds a fact as a hypothesis, when no
  term in the goal would make its rule fire.
- `:in-theory (disable ...)` or `(enable ...)` changes the rules for one
  proof. It often goes with `:use`.
- `:expand ((f ...))` opens one call of a definition.

Hints are the last resort, after rules. A hint fixes one proof. A rule fixes
every proof that needs the same fact.
:::
