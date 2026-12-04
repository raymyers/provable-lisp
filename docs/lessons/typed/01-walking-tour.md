# A walk with app

This lesson follows one small function from its definition to a proved theorem
about it. The function is `app`, which joins two lists.

Each level asks you to do something. Do it, right or wrong, and go on with
"Next". Nothing here is graded, and nothing waits for a right answer.

(This is the Provable Lisp version of the lesson, checked with `provable`. Where
Provable Lisp behaves differently from ACL2, the text says so.)

---

Here is the definition. If `x` is empty the answer is `y`; otherwise it is the
first element of `x`, put in front of the rest of `x` joined to `y`. Its
parameters and its result are lists of the same element type `A`.

Run it.

```lisp run
(defun app ((x (List A)) (y (List A))) (List A)
  (match x
    (nil y)
    ((cons h t) (cons h (app t y)))))
```

:::after
The definition was **admitted**. Before accepting a recursive definition the
prover must see that it terminates. Here the recursive call is on `t`, a part
of `x`, so the argument gets structurally smaller, and no measure is needed.
(ACL2 finds a measure, {=(acl2-count x)=}, the size of `x`, and proves that it
gets smaller.)

A definition is admitted as an axiom, so one that did not terminate could make
the logic unsound. That is why this check is required.
:::

---

### An empty list

A definition is also a program. What does this return?

```lisp predict
(app nil (list 7 8 9))
```

:::after
```lisp output
(list 7 8 9)
```

`nil` is the empty list, so the first case of the `match` applies and the
answer is the second argument.
:::

---

### Two lists

And this?

```lisp predict
(app (list 1 2 3) (list 4 5 6 7))
```

:::after
```lisp output
(list 1 2 3 4 5 6 7)
```
:::

---

### Not a list

Now a stranger one. The second argument is not a list at all.

```lisp predict expect=fail
(app (list 1 2 3) 27)
```

:::after
```lisp output
(error query :code E003 "27 has type Nat, but argument y of app must be (List Nat)." :at (1 19))
```

Provable Lisp is **typed**, and this call is rejected before it runs: `y` must be a
list of the same type as `x`.

Here the two provers differ most. ACL2 is **untyped**: there `app` never
looks at `y`, it only puts it at the end, and the answer is the three conses
of the first list ending in `27` where a list would end in `nil`, a dotted
pair. Every ACL2 function is total on every input, so ACL2's theorems must
hold for such values too, and often need hypotheses like "`x` is a true list".
Provable Lisp's functions are total on the values of their types, and a `(List A)`
always ends in `nil`.
:::

---

### One test

Here is a property worth having: joining three lists gives the same result
whichever pair is joined first.

We can test it on one example.

```lisp run
(let ((a (list 1 2))
      (b (list 3 4))
      (c (list 5 6)))
  (= (app (app a b) c)
     (app a (app b c))))
```

:::after
```lisp output
true
```

But this is one test. It says nothing about lists of other lengths.
:::

---

### Not a theorem yet

Can we ask about *all* `a`, `b` and `c` by leaving them as variables? Try it.

```lisp run expect=fail
(= (app (app a b) c)
   (app a (app b c)))
```

:::after
```lisp output
(error query :code E002 "unknown name a" :at (1 14))
```

No. An expression is a program to run, and a program cannot run on unknown
values.

To say something about all values, we state a **theorem**.
:::

---

`defthm` takes a name, the variables with their types, and a formula. It
tries to prove the formula for all values of its variables.

Complete the right-hand side so that this states associativity, and submit it.

```lisp exercise goal=associativity-of-app
(defthm associativity-of-app ((a (List A)) (b (List A)) (c (List A)))
  (= (app (app a b) c)
     ???))
```

:::hint
The other way to join three lists: first `b` and `c`, then `a` in front.
:::

:::answer
(defthm associativity-of-app ((a (List A)) (b (List A)) (c (List A)))
  (= (app (app a b) c)
     (app a (app b c))))
:::

:::after
```lisp output
(proven associativity-of-app)
```

Proved, **by induction on `a`, as in `app`**. (Provable Lisp's gate prints only the
result; {=PROVABLE_WF_DEBUG=1=} shows the induction it chose.)

The prover chose the induction from the formula. `app` recurs on its first
argument, so the proof has two cases, like the definition:

- `a` is empty. Both sides simplify to `(app b c)`.
- `a` is a cons `(cons h t)`, and the theorem is assumed for `t`. Opening
  `app` on both sides leaves the same `cons` of `h` onto two terms that the
  assumption says are equal.

The theorem holds for all lists `a`, `b` and `c`.
:::

---

### A false conjecture

What if we ask for something false? This says the order of the two lists does
not matter.

```lisp run expect=fail
(defthm app-commutes ((a (List A)) (b (List A)))
  (= (app a b) (app b a)))
```

:::after
```lisp output
(false app-commutes :counterexample ((a (list 0)) (b (list 1))))
```

Provable Lisp **tests** a theorem before it tries to prove it, and this one has a
counterexample: `(app (list 0) (list 1))` is `(list 0 1)`, and
`(app (list 1) (list 0))` is `(list 1 0)`.

ACL2 does not test first. It tries the proof, fails, and prints
**checkpoints**: what was left of each case after it had simplified as far as
it could. The first one there, for the case where `a` is not a cons, needs
`b` to equal `(app b a)`, which is false, so the formula is false.

Either way, the first question to ask of a failure is always: *is this even
true?* Provable Lisp's checkpoints carry a `:counterexample` field that answers it for
the checkpoint itself.
:::

---

A proved theorem is more than a fact on record. Run this one, a much bigger
statement about `app`.

```lisp run
(defthm trivial-consequence
  ((x1 (List A)) (x2 (List A)) (x3 (List A)) (x4 (List A))
   (x5 (List A)) (x6 (List A)) (x7 (List A)))
  (= (app (app (app (app x1 x2) (app x3 x4)) (app x5 x6)) x7)
     (app x1 (app (app x2 x3) (app (app x4 x5) (app x6 x7))))))
```

:::after
```lisp output
(proven trivial-consequence :uses (associativity-of-app))
```

Proved, and `:uses` names the theorem it used: `associativity-of-app`, as a
**rewrite rule**. Wherever the prover saw something of the shape
`(app (app a b) c)` it replaced it by `(app a (app b c))`, on both sides,
until the two sides were the same. No induction was needed.
:::

---

### Which way?

```choice
The rule made from `associativity-of-app` replaces…
( ) `(app a (app b c))` by `(app (app a b) c)` :: That is the same equation read right to left. A rule is used from the left-hand side of the `=` to the right-hand side, as you wrote it.
(x) `(app (app a b) c)` by `(app a (app b c))` :: The left-hand side of the `=` is the pattern, and the right-hand side replaces it. So nested `app`s are pushed to the right.
( ) either side by the other, whichever helps :: A rewrite rule has a direction: left-hand side to right-hand side. If it went both ways the rewriter could go back and forth forever.
```

:::after
This is the main idea of the lessons that follow. Every `defthm` **programs
the prover**: it adds a rule, and the way you write the formula decides what
the rule does.

Proving associativity a second time with the two sides swapped would be
mathematically trivial, and it would tell the rewriter to undo what the first
rule does.
:::

---

### The rule at work

When you want the fact without the rule, say so:

```lisp run
(defthm associativity-of-app-again ((a (List A)) (b (List A)) (c (List A)))
  (= (app (app a b) c)
     (app a (app b c)))
  :rule-classes nil)
```

:::after
```lisp output
(proven associativity-of-app-again :uses (associativity-of-app))
```

Proved, by the rule of the first one this time, and it adds no rule of its
own.

That is the walk: a definition that is admitted, runs as a program, and is
reasoned about; a theorem proved by induction; and the theorem used afterwards
as a rule.

Next: what to do when the prover fails on something that is true.
:::
