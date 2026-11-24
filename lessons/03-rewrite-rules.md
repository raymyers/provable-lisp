# Rules

### Theorems are rules

Every theorem you prove with `defthm` becomes a **rewrite rule**, and from
then on the prover uses it without being asked. The ACL2 authors put it this
way: when you prove a theorem, you are *programming* the prover.

So a theorem has two readings. As mathematics it is a true statement. As a
rule it is an instruction: *where you see this, write that*.

This lesson is about the second reading: when a rule is used, when it is not,
and why.

---

The functions for this lesson. `app` and `rev` are as before, and `tlp` says
that a list ends in `nil` (a "true list"). `len` is built in.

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

A first rule. The length of a join is the sum of the lengths.

```lisp run
(defthm len-app
  (equal (len (app a b))
         (+ (len a) (len b))))
```

:::after
Read it as an instruction. The **left-hand side**, `(len (app a b))`, is a
pattern, and `a` and `b` stand for anything. Wherever a term **matches** the
pattern, the prover replaces it by the right-hand side, with `a` and `b`
filled in.
:::

---

### Matching

```choice
The prover meets `(len (app (rev x) y))`. The rule `len-app` matches. What does the term become?
( ) `(+ (len x) (len y))` :: That is two steps. This rule alone only knows about `len` of an `app`; it would take another rule to say what `(len (rev x))` is.
(x) `(+ (len (rev x)) (len y))` :: Matching binds `a` to `(rev x)` and `b` to `y`, and the right-hand side is written out with those.
( ) `(len (app y (rev x)))` :: Nothing is swapped. The rule replaces the whole term by its right-hand side.
```

---

### Rules at work

Now watch it work. The hint at the end, `:do-not-induct t`, forbids
induction, so this can only be proved by rewriting. (Hints get their own
lesson. This one is the best way to see what the rules do by themselves.)

```lisp run
(defthm len-app-twice
  (equal (len (app (app a b) c))
         (+ (len a) (+ (len b) (len c))))
  :hints (("Goal" :do-not-induct t)))
```

:::after
Proved, with no induction. The rule fired on the outer `app`, then again on
the inner one, and the two sides came out identical.

That is what a good set of rules does: it drives both sides of an equation to
the same form.
:::

---

## A rule with a condition

Joining `nil` onto the end of a list changes nothing, *if* the list is a true
list. (`(app 7 nil)` is `nil`, not `7`.)

```lisp run
(defthm app-nil
  (implies (tlp x)
           (equal (app x nil) x)))
```

:::after
This is a **conditional** rule. The pattern is `(app x nil)`. But before the
rule may fire, the prover must **relieve the hypothesis**: it has to show
`(tlp x)`, for whatever `x` was matched to, from what it knows at that point.
:::

---

Here is a term that matches the pattern.

```lisp run expect=fail
(defthm app-rev-nil
  (equal (app (rev x) nil) (rev x))
  :hints (("Goal" :do-not-induct t)))
```

:::after
The checkpoint is the theorem itself, untouched. `app-nil` matched
`(app (rev x) nil)`, and did not fire.
:::

---

### Why not?

```choice
Why did `app-nil` not fire on `(app (rev x) nil)`?
( ) The pattern `(app x nil)` does not match it :: It does match: `x` is bound to `(rev x)`. (The `x` of the rule and the `x` of the theorem are different variables that happen to share a name.)
(x) Its hypothesis, `(tlp (rev x))`, could not be relieved :: Nothing the prover knows says that a `rev` is a true list. It is true; it has not been proved.
( ) Rules are not used when induction is forbidden :: An earlier level used `len-app` twice under the same hint.
```

:::after
This is the most common reason a rule you expected is not used. The prover
does not say so: the rule is just silently skipped. When a checkpoint
contains a term your rule should have rewritten, check its hypotheses first.
:::

---

### tlp-rev

So tell the prover that a `rev` is a true list.

```lisp exercise expect=fail
(defthm tlp-rev
  (tlp ???))
```

:::hint
`(tlp (rev x))`, with no hypothesis: it holds for every `x`.
:::

:::answer
(defthm tlp-rev
  (tlp (rev x)))
:::

:::after
Stated correctly, it fails, and the checkpoint is

```
(tlp (app (rev (cdr x)) (cons (car x) nil)))
```

The Method again. There is a combination of functions here that nothing
simplifies: `tlp` of an `app`.
:::

---

When is a join a true list? Only the second list decides it. State that as a
rule that gets rid of the `app`.

```lisp exercise goal=tlp-app
(defthm tlp-app
  (equal (tlp (app a b))
         ???))
```

:::hint
`(tlp b)`. The first list's ending is thrown away by `app`.
:::

:::answer
(defthm tlp-app
  (equal (tlp (app a b))
         (tlp b)))
:::

---

### Now it fires

Now both of the earlier failures, again.

```lisp run
(defthm tlp-rev
  (tlp (rev x)))

(defthm app-rev-nil
  (equal (app (rev x) nil) (rev x))
  :hints (("Goal" :do-not-induct t)))
```

:::after
`tlp-rev` is not an equation, and it is still a rule: it rewrites
`(tlp (rev x))` to `t`. That is exactly what `app-nil` needed to relieve its
hypothesis, so this time it fired.
:::

---

## A rule that can never fire

`rot` moves the first element of a list to the end. It is not recursive: it
is a short name for a combination of other functions.

```lisp run
(defun rot (x)
  (app (cdr x) (list (car x))))
```

---

### Predict rot

```lisp predict
(rot '(1 2 3))
```

---

### Two length rules

Two rules about length. Reversing a list does not change its length. Nor
does rotating it (provided there is a first element to move).

```lisp run
(defthm len-rev
  (equal (len (rev x)) (len x)))

(defthm len-rot
  (implies (consp x)
           (equal (len (rot x)) (len x))))
```

---

And here is a theorem that looks like those two rules, one after the other:
`len-rot` with `(rev y)` for `x`, then `len-rev`.

```lisp run expect=fail
(defthm len-rot-rev
  (implies (consp (rev y))
           (equal (len (rot (rev y))) (len y)))
  :hints (("Goal" :do-not-induct t)))
```

:::after
Look for `rot` in the checkpoint. It is not there.
:::

---

### Why not?

```choice
The hypothesis `(consp (rev y))` was given, so it was not that. Why did `len-rot` not fire?
( ) The rule is about `x`, and the theorem is about `(rev y)` :: Variables in a rule match any term, so `x` matches `(rev y)`.
(x) `rot` was expanded before the rule was tried, so its pattern never appeared :: The prover opens non-recursive functions at once. By the time it looked for `(len (rot ...))`, the term was already `(len (app (cdr ...) ...))`.
( ) `len-rot` was proved too recently to be used :: A rule is available as soon as it is proved. (Newer rules are in fact tried first.)
```

:::after
The ACL2 documentation gives this as a rule of thumb: **do not put a
non-recursive function in the left-hand side of a rule**, because it will
have been expanded away before the rule is looked for.

There are two ways out. State the rule about the expanded form. Or keep the
name and stop the prover from opening it.
:::

---

### Disable rot

The second way: **disable** `rot`. Its definition stays, but the prover no
longer opens it, and reasons about it only through the rules you proved.

```lisp run
(in-theory (disable rot))

(defthm len-rot-rev
  (implies (consp (rev y))
           (equal (len (rot (rev y))) (len y)))
  :hints (("Goal" :do-not-induct t)))
```

:::after
This is a common way to work: define a concept, prove its laws while the
definition is open, then disable it and reason with the laws.
:::

---

## Two rules that undo each other

### Both directions

Associativity, in the direction from the first lesson, and then the same
equation written the other way round. Both are true, and both are proved.

```lisp run
(defthm app-assoc
  (equal (app (app a b) c)
         (app a (app b c))))

(defthm app-assoc-back
  (equal (app a (app b c))
         (app (app a b) c)))
```

---

### A loop

Now anything with two `app`s in it.

```lisp run expect=fail
(defthm four-lists
  (equal (app (app a b) (app c d))
         (app a (app b (app c d)))))
```

:::after
The first rule regroups to the right, the second regroups back to the left,
and the first applies again. Real ACL2 would run until it exhausts its stack;
this prover gives up when the rewriting gets too deep and says what it
suspects.

Nothing is wrong with either theorem. What is wrong is the *program* they
make together. ("Start over" clears the session; in the editor you would
delete `app-assoc-back`.)
:::

---

### Which way round?

```choice
You are about to prove an equation as a rule. Which way round should it go?
( ) It does not matter, as long as it is true :: True is necessary, and it is not enough: the last level had two true rules that loop.
( ) Always with the shorter side on the right :: Often the right-hand side is shorter, but `len-app` and `rev-app` both make the term longer, and both are good rules.
(x) Toward one chosen normal form, the same choice every time :: Decide which of the equivalent shapes you want to see (`app`s nested to the right; `rev` and `len` pushed in toward the variables) and make every rule move toward it. Then equal terms end up identical, and no two rules pull in opposite directions.
```

:::after
What this lesson covered:

- A rule is used when its left-hand side **matches** and its hypotheses can
  be **relieved**.
- A rule that is silently not used usually has a hypothesis that needs a
  lemma of its own.
- A theorem that is not an equation is a rule that rewrites to `t`.
- A non-recursive function in a left-hand side is expanded away before the
  rule is tried: restate the rule, or disable the function.
- Choose a normal form, and point every rule toward it.
:::
