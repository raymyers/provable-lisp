# A walk with app

This lesson follows one small function from its definition to a proved theorem
about it. The function is `app`, which joins two lists.

Each level asks you to do something. Do it, right or wrong, and go on with
"Next". Nothing here is graded, and nothing waits for a right answer. The
panel at the side keeps what has been defined and proved so far.

---

Here is the definition. If `x` is empty the answer is `y`; otherwise it is the
first element of `x`, put in front of the rest of `x` joined to `y`.

Run it.

```lisp run
(defun app (x y)
  (cond ((endp x) y)
        (t (cons (car x)
                 (app (cdr x) y)))))
```

:::after
The definition was **admitted**. Before accepting a recursive definition the
prover must see that it terminates. It found a measure, `(acl2-count x)`, the
size of `x`, and proved that the measure gets smaller in the recursive call.

A definition is admitted as an axiom, so one that did not terminate could make
the logic unsound. That is why this proof is required.
:::

---

### An empty list

A definition is also a program. What does this return?

```lisp predict
(app nil '(x y z))
```

:::after
`nil` is the empty list, so `(endp nil)` is true and the answer is the second
argument.
:::

---

### Two lists

And this?

```lisp predict
(app '(1 2 3) '(4 5 6 7))
```

---

### Not a list

Now a stranger one. The second argument is not a list at all.

```lisp predict
(app '(a b c) 27)
```

:::after
ACL2 is **untyped**. `app` never looks at `y`; it only puts it at the end. The
result is the three conses of the first list, ending in `27` where a list
would end in `nil`, which prints as a dotted pair.

Every ACL2 function is total: it returns something for every input.
:::

---

### Not lists at all

So what about a first argument that is not a list?

```lisp predict
(app 7 27)
```

:::after
`(endp 7)` is true, because `7` is not a cons, so the answer is `y`.

A real ACL2 session, by default, stops here with a *guard violation*: `endp`
is meant for lists, and ACL2 checks such expectations when it runs code.
Guards are about running programs. The logic itself says what you just saw,
and this page works in the logic.
:::

---

### One test

Here is a property worth having: joining three lists gives the same result
whichever pair is joined first.

We can test it on one example.

```lisp run
(let ((a '(1 2))
      (b '(3 4))
      (c '(5 6)))
  (equal (app (app a b) c)
         (app a (app b c))))
```

:::after
`t` means true. But this is one test. It says nothing about lists of other
lengths, or about things that are not lists, like the `27` from before.
:::

---

### Not a theorem yet

Can we ask about *all* `a`, `b` and `c` by leaving them as variables? Try it.

```lisp run expect=fail
(equal (app (app a b) c)
       (app a (app b c)))
```

:::after
No. A form typed at the top level is a program to run, and a program cannot
run on unknown values.

To say something about all values, we state a **theorem**.
:::

---

`defthm` takes a name and a formula. It tries to prove the formula for all
values of its variables.

Complete the right-hand side so that this states associativity, and submit it.

```lisp exercise goal=associativity-of-app
(defthm associativity-of-app
  (equal (app (app a b) c)
         ???))
```

:::hint
The other way to join three lists: first `b` and `c`, then `a` in front.
:::

:::answer
(defthm associativity-of-app
  (equal (app (app a b) c)
         (app a (app b c))))
:::

:::after
If it was proved, the message says how: **by induction on `a`, as in `app`**.

The prover chose the induction from the formula. `app` recurs on its first
argument, so the proof has two cases, like the definition:

- `a` is empty. Both sides simplify to `(app b c)`.
- `a` is a cons, and the theorem is assumed for `(cdr a)`. Opening `app` on
  both sides leaves the same `cons` of `(car a)` onto two terms that the
  assumption says are equal.

The theorem holds for every `a`, `b` and `c`, including the ones that are not
lists.
:::

---

### A false conjecture

What if we ask for something false? This says the order of the two lists does
not matter.

```lisp run expect=fail
(defthm app-commutes
  (equal (app a b) (app b a)))
```

:::after
The proof fails, and the prover prints **checkpoints**: what was left of each
case after it had simplified as far as it could.

Look at the first one. When `a` is not a cons, it needs `b` to equal
`(app b a)`. Take `a` to be `7` and `b` to be `'(1)`: then `(app b a)` is
`(1 . 7)`, not `(1)`. So that checkpoint is false, and so is the formula.

The first question to ask of a checkpoint is always: *is this even true?*
:::

---

A proved theorem is more than a fact on record. Run this one, a much bigger
statement about `app`.

```lisp run
(defthm trivial-consequence
  (equal (app (app (app (app x1 x2) (app x3 x4)) (app x5 x6)) x7)
         (app x1 (app (app x2 x3) (app (app x4 x5) (app x6 x7))))))
```

:::after
Proved, and this time the message mentions no induction. The prover used
`associativity-of-app` as a **rewrite rule**: wherever it saw something of the
shape `(app (app a b) c)` it replaced it by `(app a (app b c))`, on both sides,
until the two sides were the same.
:::

---

### Which way?

```choice
The rule made from `associativity-of-app` replaces…
( ) `(app a (app b c))` by `(app (app a b) c)` :: That is the same equation read right to left. A rule is used from the left-hand side of the `equal` to the right-hand side, as you wrote it.
(x) `(app (app a b) c)` by `(app a (app b c))` :: The left-hand side of the `equal` is the pattern, and the right-hand side replaces it. So nested `app`s are pushed to the right.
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
(defthm associativity-of-app-again
  (equal (app (app a b) c)
         (app a (app b c)))
  :rule-classes nil)
```

:::after
That is the walk: a definition that is admitted, runs as a program, and is
reasoned about; a theorem proved by induction; and the theorem used afterwards
as a rule.

Next: what to do when the prover fails on something that is true.
:::
