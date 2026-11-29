# Rules

### Theorems are rules

Every theorem you prove with `defthm` becomes a **rewrite rule**, and from
then on the prover uses it without being asked. The ACL2 authors put it this
way: when you prove a theorem, you are *programming* the prover.

So a theorem has two readings. As mathematics it is a true statement. As a
rule it is an instruction: *where you see this, write that*.

This lesson is about the second reading: when a rule is used, when it is not,
and why.

(This is the typed-Canon version of the lesson, checked with `canon`. Where
Canon behaves differently from ACL2, the text says so.)

---

The functions for this lesson. `app` and `rev` are as before. `allz` says that
every element of a list of numbers is `0`, and `sum` adds them up. `len` is
built in.

```lisp run
(defun app ((x (List A)) (y (List A))) (List A)
  (match x
    (nil y)
    ((cons h t) (cons h (app t y)))))

(defun rev ((x (List A))) (List A)
  (match x
    (nil nil)
    ((cons h t) (app (rev t) (list h)))))

(defun allz ((x (List Nat))) Bool
  (match x
    (nil true)
    ((cons h t) (and (= h 0) (allz t)))))

(defun sum ((x (List Nat))) Nat
  (match x
    (nil 0)
    ((cons h t) (+ h (sum t)))))
```

---

A first rule. The length of a join is the sum of the lengths.

```lisp run
(defthm len-app ((a (List A)) (b (List A)))
  (= (len (app a b))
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
(defthm len-app-twice ((a (List A)) (b (List A)) (c (List A)))
  (= (len (app (app a b) c))
     (+ (len a) (+ (len b) (len c))))
  :hints (("Goal" :do-not-induct t)))
```

:::after
```lisp output
(proven len-app-twice :uses (len-app))
```

Proved, with no induction. The rule fired on the outer `app`, then again on
the inner one, and the two sides came out identical.

That is what a good set of rules does: it drives both sides of an equation to
the same form.
:::

---

## A rule with a condition

In ACL2 this lesson's conditional rule is `app-nil`: joining `nil` onto the
end of a list changes nothing, *if* the list is a true list, one that ends in
`nil`. In Canon every `(List A)` ends in `nil`, so `app-nil` needs no
condition (the last lesson proved it without one).

A condition the types do not give is `allz`: the sum of a list of zeros is
zero.

```lisp run
(defthm sum-allz ((x (List Nat)))
  (implies (allz x)
           (= (sum x) 0)))
```

:::after
This is a **conditional** rule. The pattern is `(sum x)`. But before the rule
may fire, the prover must **relieve the hypothesis**: it has to show
`(allz x)`, for whatever `x` was matched to, from what it knows at that point.
:::

---

Here is a term that matches the pattern: the sum of the reverse of a list of
zeros.

```lisp run expect=fail
(defthm sum-rev-allz ((x (List Nat)))
  (implies (allz x)
           (= (sum (rev x)) 0))
  :hints (("Goal" :do-not-induct t)))
```

:::after
```lisp output
(checkpoint sum-rev-allz
  :goal-name "Goal'"
  :hyps ((allz x))
  :goal (= (sum (rev x)) 0)
  ...
  :near-misses ((sum-allz (allz (rev x))))
  ...)
```

`sum-allz` matched `(sum (rev x))`, and did not fire. The checkpoint says so:
`:near-misses` lists each rule whose pattern matched there, with the
hypothesis it could not relieve.
:::

---

### Why not?

```choice
Why did `sum-allz` not fire on `(sum (rev x))`?
( ) The pattern `(sum x)` does not match it :: It does match: `x` is bound to `(rev x)`. (The `x` of the rule and the `x` of the theorem are different variables that happen to share a name.)
(x) Its hypothesis, `(allz (rev x))`, could not be relieved :: The theorem's hypothesis is `(allz x)`, about `x`, not about `(rev x)`. Nothing the prover knows connects the two. It is true; it has not been proved.
( ) Rules are not used when induction is forbidden :: An earlier level used `len-app` twice under the same hint.
```

:::after
This is the most common reason a rule you expected is not used. ACL2 does not
say so: there the rule is silently skipped, and you learn to check the
hypotheses of the rule that should have fired. Canon prints it as a
near-miss.
:::

---

### allz-rev

So tell the prover that the reverse of a list of zeros is a list of zeros.

```lisp exercise goal=allz-rev
(defthm allz-rev ((x (List Nat)))
  (implies (allz x)
           ???))
```

:::hint
`(allz (rev x))`.
:::

:::answer
(defthm allz-rev ((x (List Nat)))
  (implies (allz x)
           (allz (rev x))))
:::

:::after
`allz-rev` is not an equation, and it is still a rule: it rewrites
`(allz (rev x))` to `true` wherever `(allz x)` can be relieved.

(In ACL2 the corresponding lemma, `(tlp (rev x))`, fails first, and needs a
lemma about `tlp` of an `app`. Canon proved this one alone, by generalizing as
in the last lesson.)
:::

---

### Does it fire now?

Now the earlier failure, again.

```lisp run expect=fail
(defthm sum-rev-allz ((x (List Nat)))
  (implies (allz x)
           (= (sum (rev x)) 0))
  :hints (("Goal" :do-not-induct t)))
```

:::after
```lisp output
(checkpoint sum-rev-allz
  :goal-name "Goal'"
  ...
  :near-misses ((sum-allz (allz (rev x))))
  ...)
```

The same near-miss. Here Canon differs from ACL2. ACL2 relieves a hypothesis
by rewriting it with the other rules (**backchaining**): it would rewrite
`(allz (rev x))` with `allz-rev`, relieve `allz-rev`'s own hypothesis
`(allz x)` from the theorem's, and fire `sum-allz`. Canon does not chain yet:
a rule's hypotheses must follow from the goal's hypotheses and the
definitions, without other rules.

There are two ways through: hand the prover the fact, or state a better rule.
:::

---

### Hand it the fact

A `:use` hint adds a theorem as a hypothesis of the goal. (The lesson on hints
has more.) With `allz-rev` as a hypothesis, `(allz (rev x))` follows from the
hypotheses, and `sum-allz` fires.

```lisp run
(defthm sum-rev-allz ((x (List Nat)))
  (implies (allz x)
           (= (sum (rev x)) 0))
  :hints (("Goal" :do-not-induct t :use (allz-rev))))
```

:::after
```lisp output
(proven sum-rev-allz :uses (allz-rev sum-allz))
```

That fixes this one proof. The next theorem about the sum of a reverse will
need the same hint.
:::

---

### A better rule

The other way is a rule that needs no hypothesis at all. What is the sum of a
reverse, for any list?

```lisp exercise goal=sum-rev
(defthm sum-rev ((x (List Nat)))
  (= (sum (rev x))
     ???))
```

:::hint
Reversing does not change the elements, so it does not change their sum:
`(sum x)`.
:::

:::answer
(defthm sum-rev ((x (List Nat)))
  (= (sum (rev x))
     (sum x)))
:::

---

### Now it fires

```lisp run
(defthm sum-rev-allz ((x (List Nat)))
  (implies (allz x)
           (= (sum (rev x)) 0))
  :hints (("Goal" :do-not-induct t)))
```

:::after
```lisp output
(proven sum-rev-allz :uses (sum-allz sum-rev))
```

`sum-rev` rewrote `(sum (rev x))` to `(sum x)`, and there `sum-allz`'s
hypothesis is `(allz x)`, which the theorem has. No chaining, and no hint.
`sum-rev` moves `rev` inward, away from `sum`, which is the kind of rule the
last lesson ended on.
:::

---

## A rule about a non-recursive function

`rot` moves the first element of a list to the end. It is not recursive: it
is a short name for a combination of other functions.

```lisp run
(defun rot ((x (List A))) (List A)
  (match x
    (nil nil)
    ((cons h t) (app t (list h)))))
```

---

### Predict rot

```lisp predict
(rot (list 1 2 3))
```

:::after
```lisp output
(list 2 3 1)
```
:::

---

### Two length rules

Two rules about length. Neither reversing a list nor rotating it changes its
length.

```lisp run
(defthm len-rev ((x (List A)))
  (= (len (rev x)) (len x)))

(defthm len-rot ((x (List A)))
  (= (len (rot x)) (len x)))
```

:::after
`len-rot` is proved, with a warning:

```lisp output
(warning len-rot
  :code W002
  "the rule's left side calls the non-recursive def rot, which opens before the rule can match a call that rewriting produces (a call written in the goal still matches)"
  :defs (rot))
```

ACL2 gives the same warning. The next level shows what it is about.
:::

---

And here is a theorem that looks like those two rules, one after the other:
`len-rot` with `(rev y)` for `x`, then `len-rev`.

```lisp run
(defthm len-rot-rev ((y (List A)))
  (= (len (rot (rev y))) (len y))
  :hints (("Goal" :do-not-induct t)))
```

:::after
```lisp output
(proven len-rot-rev :uses (len-rev len-rot))
```

In Canon it is proved, by the two rules: `len-rot` fired at
`(len (rot (rev y)))` before `rot` was opened, because the goal is written
with that call, as the warning says. Where rewriting produces a call of
`rot`, `rot` opens first and the rule does not fire. (`len-rot-rev` gets the
same warning, as a rule about `rot`.)
In ACL2 the same theorem **fails**, and there is no `rot` left in its
checkpoint.
:::

---

### Why not, in ACL2?

```choice
In ACL2 the hypotheses were given and both rules were proved. Why did `len-rot` not fire there?
( ) The rule is about `x`, and the theorem is about `(rev y)` :: Variables in a rule match any term, so `x` matches `(rev y)`.
(x) `rot` was expanded before the rule was tried, so its pattern never appeared :: ACL2 opens non-recursive functions at once. By the time it looked for `(len (rot ...))`, the term was already `(len (app (cdr ...) ...))`.
( ) `len-rot` was proved too recently to be used :: A rule is available as soon as it is proved. (Newer rules are in fact tried first.)
```

:::after
The ACL2 documentation gives this as a rule of thumb: **do not put a
non-recursive function in the left-hand side of a rule**, because it may have
been expanded away before the rule is looked for. That is what W002 warns
about, in both provers.

There are two ways out. State the rule about the expanded form. Or keep the
name and stop the prover from opening it.
:::

---

### Disable rot

The second way: **disable** `rot`. Its definition stays, but the prover no
longer opens it, and reasons about it only through the rules you proved.

```lisp run
(in-theory (disable rot))

(defthm len-rot-rev ((y (List A)))
  (= (len (rot (rev y))) (len y))
  :hints (("Goal" :do-not-induct t)))
```

:::after
```lisp output
(proven len-rot-rev :uses (len-rev len-rot))
```

Proved again, and this time without the warning: with `rot` disabled, nothing
can open it before the rule is tried.

This is a common way to work: define a concept, prove its laws while the
definition is open, then disable it and reason with the laws.
:::

---

## Two rules that undo each other

### Both directions

Associativity, in the direction from the first lesson, and then the same
equation written the other way round. Both are true, and both are proved.

```lisp run
(defthm app-assoc ((a (List A)) (b (List A)) (c (List A)))
  (= (app (app a b) c)
     (app a (app b c))))

(defthm app-assoc-back ((a (List A)) (b (List A)) (c (List A)))
  (= (app a (app b c))
     (app (app a b) c)))
```

---

### A loop

Now anything with two `app`s in it.

```lisp run expect=fail
(defthm four-lists ((a (List A)) (b (List A)) (c (List A)) (d (List A)))
  (= (app (app a b) (app c d))
     (app a (app b (app c d)))))
```

:::after
```lisp output
(checkpoint four-lists
  ...
  :steps 110000
  ...
  :looped (app-assoc-back app-assoc)
  ...)
```

The first rule regroups to the right, the second regroups back to the left,
and the first applies again. Real ACL2 would run until it exhausts its stack;
Canon gives up when the proof runs out of steps, and names the rules that went
round (`:looped`), with what each last rewrote (`:rewrites`).

Nothing is wrong with either theorem. What is wrong is the *program* they
make together. (In the file you would delete `app-assoc-back`, or give it
`:rule-classes nil`.)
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
- A rule that is not used usually has a hypothesis that needs a lemma of its
  own. Canon lists it under `:near-misses`. Canon does not use one rule to
  relieve another's hypothesis (ACL2 does): give the fact with `:use`, or,
  better, state a rule that needs no hypothesis there.
- A theorem that is not an equation is a rule that rewrites to `true`.
- A non-recursive function in a left-hand side may be expanded away before the
  rule is tried (W002): restate the rule, or disable the function.
- Choose a normal form, and point every rule toward it.
:::
