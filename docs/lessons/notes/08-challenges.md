# 8. Introductory challenges

Source: [introductory-challenges](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____INTRODUCTORY-CHALLENGES)
and its problem and answer topics. The page says to do each problem in a fresh
session, by The Method, and not to look at the answers until truly stuck.
Re-discovering a lemma in a later problem is part of the training.

The events are in [`test/transcripts/acl2-challenges.lsp`](../../test/transcripts/acl2-challenges.lsp),
and lesson 5 (`../05-challenges.md`) walks through problems 2 to 4.

## The problems, and what the answers teach

**Problem 1: `(equal (rev (rev (rev x))) (rev x))`**, with `rev` defined by
`append`.

- The first attempt gives a checkpoint containing
  `(rev (append (rev (cdr x)) (list (car x))))`, which suggests `rev-append`:
  `(equal (rev (append a b)) (append (rev b) (rev a)))`. With it the theorem
  is proved.
- The answer notes an alternative: `rev-rev`, under `(true-listp x)`. It is
  found from the statement itself, as a simpler composition of the same
  functions.
- Teaches: read the checkpoint, name the combination of symbols, prove a rule
  about it.

**Problem 2: `(subsetp x x)`.**

- Checkpoint: `(implies (and (consp x) (subsetp (cdr x) (cdr x))) (subsetp (cdr x) x))`.
- That suggests generalizing to `subsetp-cdr`:
  `(implies (subsetp a (cdr b)) (subsetp a b))`.
- The answer points out that a version with the extra hypothesis `(consp b)`
  also works, and that the hypothesis is unnecessary because `(cdr b)` is
  `nil` when `b` is not a cons. The stronger rule is preferred.
- Teaches: generalize the checkpoint; drop hypotheses that the untyped logic
  does not need.

**Problem 3: `(equal (dupsp (rev x)) (dupsp x))`.**

- The checkpoint suggests `dupsp-append`:
  `(implies (not (member e x)) (equal (dupsp (append x (list e))) (dupsp x)))`.
- Proving that needs `member-append`, stated with `iff` because `member` does
  not return a boolean.
- Then the main theorem fails again **with the same checkpoint**. The rule
  matches but did not fire: its hypothesis, `(not (member (car x) (rev (cdr x))))`,
  could not be relieved from `(not (member (car x) (cdr x)))`. The answer
  shows two ways to find that out, thinking and the break-rewrite tool
  (`:brr t`, `:monitor`, `:eval`). The fix is `member-rev`:
  `(iff (member e (rev x)) (member e x))`.
- Teaches: "why wasn't my rule used?", the fourth reason of topic 3; and `iff`
  rules.

**Problem 4: collect one copy of each element.** Open-ended.

- Define `collect-once`; prove it returns a subset with no duplicates. Easy:
  one lemma, `member-collect-once`.
- Then a tail-recursive `while-loop-version` with an accumulator, from
  pseudo-code, and the same two properties for it, proved twice: by relating
  it to `collect-once`, and directly. Each takes about a dozen lemmas. The
  answer topic is a long annotated script showing the stack of lemmas as The
  Method generates it.
- The problem ends by asking whether these two properties are all one would
  want, and observes that `(subsetp x (collect-once x))` was not proved.
- Teaches: accumulators need generalized lemmas; and specifications can be
  incomplete.

## Status in this REPL (2026-11-22)

All of it is proved, and checked by `mm0-c`, in the transcript above, which
also keeps the failing first attempts. Real ACL2 8.6 was run on the same
events (without the prelude) for comparison: it proves them all.

Where the route differs from ACL2's:

| Event | ACL2 8.6 | Here |
| --- | --- | --- |
| `rev-append` | proved, by a generalization and a second induction | needs `associativity-of-append` first; its failed checkpoint is an instance of it (lesson 2 uses this) |
| `subsetp-reflexive`, first try | fails; checkpoint `(subsetp (cdr x) x)` under the induction hypothesis | fails with the same conclusion; the induction hypothesis is not printed |
| `dupsp-rev` after `member-rev` | proved, by four nested inductions | one checkpoint left, the case `(member (car x) (cdr x))`; proved after `dupsp-append-member` |
| `member-collect-once` | proved, with a second induction | proved by one induction |

Fixed on 2026-11-22 to get here: `iff` theorems as rules for tests; a
variable assumed false is `nil`; induction hypotheses simplified again when
a case assumes a variable equal to a term; an `iff` rule can relieve the
hypothesis of another rule.

## For the lessons

Lesson 5 covers problems 2 and 3 and the first part of 4. Still open:

1. the prelude functions as built-ins or a bundled book;
2. proving `rev-append` without being given associativity first, as ACL2
   does (lesson 2 currently relies on it failing);
3. the second part of problem 4, the accumulator version, which has not been
   tried here.
