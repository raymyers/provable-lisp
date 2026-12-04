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
(defthm name ((var Type) ...)
  formula
  :hints (("Goal" hint ...)))
```

`"Goal"` is the name of the theorem's top goal. This lesson goes through the
five hints used most.

(This is the Provable Lisp version of the lesson, checked with `provable`. Where
Provable Lisp behaves differently from ACL2, the text says so.)

---

The usual functions.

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

## `:do-not-induct`

### Just look

This one forbids induction. It is used to *look*, more than to prove: it
shows what is left when the rules have done all they can, before induction
changes the goal into something harder to read.

```lisp run expect=fail
(defthm app-assoc-try ((a (List A)) (b (List A)) (c (List A)))
  (= (app (app a b) c)
     (app a (app b c)))
  :hints (("Goal" :do-not-induct t)))
```

:::after
```lisp output
(checkpoint app-assoc-try
  :goal-name "Goal"
  :goal (= (app (app a b) c) (app a (app b c)))
  ...)
```

The checkpoint is the goal, unchanged. So no rule applies to it, and this
theorem really does need an induction. (Its `:blocked` field says why nothing
opened: each `app` waits on a variable.)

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
(defthm app-assoc-by-b ((a (List A)) (b (List A)) (c (List A)))
  (= (app (app a b) c)
     (app a (app b c)))
  :rule-classes nil
  :hints (("Goal" :induct (app b c))))
```

:::after
It was proved, but not directly. The gate prints only `(proven
app-assoc-by-b)`; run it with {=PROVABLE_WF_DEBUG=1=} to see the work on stderr:
after the induction on `b`, neither case closed by simplification, and each
was pushed and proved by an induction of its own. (ACL2 does the same: two
more inductions, both on `a`.)

(`:rule-classes nil` proves the theorem without making it a rule, so that the
next level can prove the same thing again.)
:::

---

### Why poor?

```choice
Why was induction on `b` a poor choice for `(= (app (app a b) c) (app a (app b c)))`?
( ) `b` occurs twice on each side :: Each of `a`, `b` and `c` occurs once on each side.
(x) `app` recurses on its first argument, and `b` is not the first argument of the outer calls :: Replacing `b` by a cons lets `(app b c)` take a step, but `(app a b)` and `(app a ...)` are stuck until something is known about `a`. With `a` as a cons, every `app` on the left can step.
( ) Induction on the middle variable is never allowed :: It is allowed, as you saw. It was only unhelpful.
```

---

### A good scheme

Give the hint that follows `a`.

```lisp exercise goal=app-assoc
(defthm app-assoc ((a (List A)) (b (List A)) (c (List A)))
  (= (app (app a b) c)
     (app a (app b c)))
  :hints (("Goal" :induct ???)))
```

:::hint
Any call that recurses down `a` will do. The one already in the theorem is
`(app a b)`.
:::

:::answer
(defthm app-assoc ((a (List A)) (b (List A)) (c (List A)))
  (= (app (app a b) c)
     (app a (app b c)))
  :hints (("Goal" :induct (app a b))))
:::

:::after
One induction, and both cases close by simplification. This is also what the
prover chooses with no hint at all. The hint matters in proofs where its own
choice is wrong, and there the call you give is often a function written only
to describe the induction you want.
:::

---

## `:use`

### Two rules

Two more rules, for the next example. The second says that reversing twice
gives back the list. (In ACL2 it needs the hypothesis that `x` is a true
list; a Provable Lisp `(List A)` always is one.)

```lisp run
(defthm rev-app ((a (List A)) (b (List A)))
  (= (rev (app a b))
     (app (rev b) (rev a))))

(defthm rev-rev ((x (List A)))
  (= (rev (rev x)) x))
```

---

### Rules alone

If two lists have the same reverse, they are the same list. First, a look at
what the rules make of it.

```lisp run expect=fail
(defthm rev-injective-try ((a (List A)) (b (List A)))
  (implies (= (rev a) (rev b))
           (= a b))
  :hints (("Goal" :do-not-induct t)))
```

:::after
```lisp output
(checkpoint rev-injective-try
  :goal-name "Goal'"
  :hyps ((= (rev a) (rev b)))
  :goal (= a b)
  ...)
```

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

```lisp run
(defthm rev-injective ((a (List A)) (b (List A)))
  (implies (= (rev a) (rev b))
           (= a b))
  :rule-classes nil
  :hints (("Goal" :do-not-induct t
                  :use ((:instance rev-rev (x a))
                        (:instance rev-rev (x b))))))
```

:::after
```lisp output
(proven rev-injective :uses (rev-rev))
```

Proved. (`:rule-classes nil` because its conclusion, `(= a b)`, equates two
variables: as a rule it would rewrite every list. ACL2 refuses to make that
rule.)

In ACL2 this step **fails**, with the same checkpoint as before, and the two
added hypotheses are not in it.
:::

---

### Where did they go, in ACL2?

```choice
In ACL2 the hint added the hypothesis {=(equal (rev (rev a)) a)=}. What happened to it there?
(x) The rule `rev-rev` rewrote it to `t` :: The hypothesis contains `(rev (rev a))`, which is exactly what the rule rewrites, to `a`. That leaves {=(equal a a)=}: true, and useless. The rule destroyed its own instance.
( ) `:use` and `:do-not-induct` cannot be combined :: They can; Provable Lisp just did.
( ) The instance was wrong: `rev-rev` has no variable `a` :: {=(x a)=|=x: a=} says to put `a` in place of the theorem's `x`, which is what was wanted.
```

:::after
The ACL2 documentation warns about exactly this. A theorem you `:use` is
usually also an enabled rule, and the first thing ACL2's simplifier does with
the new hypothesis is rewrite it with that rule. ACL2's answer is the hint
`:in-theory (disable rev-rev)` next to the `:use`.

Provable Lisp rewrites the goal with the rules, not the hypotheses, so a `:use`
instance survives as it was given, and that pair is not needed here.
:::

---

## `:in-theory`

### A closed definition

`:in-theory` changes which rules and definitions the prover may use, for one
proof. Its global form is the event `(in-theory ...)`.

Suppose `app` is disabled, as one does once enough rules about a function
have been proved: it is no longer opened, and the prover reasons about it
only with the rules.

```lisp run expect=fail
(in-theory (disable app))

(defthm len-app-step-try ((h A) (t (List A)) (y (List A)))
  (= (len (app (cons h t) y))
     (+ 1 (len (app t y))))
  :hints (("Goal" :do-not-induct t)))
```

:::after
```lisp output
(checkpoint len-app-step-try
  :goal-name "Goal"
  :goal (= (len (app (cons h t) y)) (+ 1 (len (app t y))))
  :blocked (((len (app (cons h t) y)) :waits-on (app (cons h t) y) :because (call app))
            ...)
  ...)
```

`(in-theory ...)` was accepted. The theorem failed: it is one step of `app`'s
definition, and the prover may not take that step. `:blocked` says so:
`(app (cons h t) y)` waits because `app` is disabled.
:::

---

Enable `app` for this one proof: add `:in-theory (enable app)` to the hint.

```lisp exercise goal=len-app-step
(defthm len-app-step ((h A) (t (List A)) (y (List A)))
  (= (len (app (cons h t) y))
     (+ 1 (len (app t y))))
  :hints (("Goal" :do-not-induct t)))
```

:::hint
Inside the `("Goal" ...)` list, after `:do-not-induct t`, add
`:in-theory (enable app)`.
:::

:::answer
(defthm len-app-step ((h A) (t (List A)) (y (List A)))
  (= (len (app (cons h t) y))
     (+ 1 (len (app t y))))
  :hints (("Goal" :do-not-induct t
                  :in-theory (enable app))))
:::

---

### Still disabled

The hint's theory lasted for that one proof. Check that `app` is disabled
again.

```lisp run expect=fail
(defthm app-cons ((h A) (y (List A)))
  (= (app (cons h nil) y) (cons h y))
  :hints (("Goal" :do-not-induct t)))
```

:::after
Not proved: one step of `app` again, and `app` is closed. (A disabled
definition still runs on constants: `(app (list 1) (list 2))` would be
evaluated. Here `y` is a variable.)
:::

---

## `:expand`

An `:expand` hint names a call to open, wherever it occurs, whatever the
theory says. It is narrower than enabling the whole definition. Prove
`len-app-step` once more, this time with `:expand` instead of `:in-theory`.

```lisp exercise goal=len-app-step
(defthm len-app-step ((h A) (t (List A)) (y (List A)))
  (= (len (app (cons h t) y))
     (+ 1 (len (app t y))))
  :hints (("Goal" :do-not-induct t
                  :expand (???))))
```

:::hint
The call to open is the one on the left-hand side: `(app (cons h t) y)`. So
the hint reads `:expand ((app (cons h t) y))`, a list of calls with one call
in it.
:::

:::answer
(defthm len-app-step ((h A) (t (List A)) (y (List A)))
  (= (len (app (cons h t) y))
     (+ 1 (len (app t y))))
  :hints (("Goal" :do-not-induct t
                  :expand ((app (cons h t) y)))))
:::

:::after
In ACL2 this hint is needed more often than here, and with the function
enabled: its simplifier is cautious about opening a recursive call when it
cannot see that doing so helps, and `:expand` overrules it. Provable Lisp opens a
recursive call only when the argument it recurses on is a constructor, and
`:expand` overrules that too.
:::

---

### Rule or hint?

```choice
A proof fails. The checkpoint contains a term that a rule you proved earlier should have rewritten, and did not. What do you try first?
( ) A `:use` hint with that rule :: It may get this one proof through, but the rule will fail the same way in the next proof.
(x) Find out why the rule did not fire, and fix that :: Usually a hypothesis could not be relieved (Provable Lisp lists it under `:near-misses`; prove the missing lemma), or the term is not in the form of the rule's left-hand side (restate the rule). A repaired rule keeps working; a hint has to be written again each time.
( ) An `:in-theory` hint that enables everything :: Rules are enabled unless you disabled them, so this changes nothing.
```

:::after
The hints of this lesson:

- `:do-not-induct t` shows what rewriting alone leaves.
- `:induct (f ...)` chooses the induction, by naming a call to follow.
- `:use ((:instance thm (v term) ...))` adds a fact as a hypothesis, when no
  term in the goal would make its rule fire.
- `:in-theory (disable ...)` or `(enable ...)` changes the rules and
  definitions for one proof. In ACL2 it often goes with `:use`.
- `:expand ((f ...))` opens a call of a definition.

Hints are the last resort, after rules. A hint fixes one proof. A rule fixes
every proof that needs the same fact.
:::
