# ACL2 lessons

A short course on using an ACL2-style prover, run in this REPL. It starts from
the tutorial pages of the ACL2 documentation.

- The lessons are the numbered Markdown files here, listed in `index.json`.
  In this copy they are run only as tests (see "Lessons" in `../README.md`).
- `notes/` holds reading notes on the source pages: what each lesson should
  cover and what the REPL can and cannot do for it today.

## Lessons so far

| Lesson | From | Covers |
| --- | --- | --- |
| `01-walking-tour.md` | the Walking Tour | defining and running `app`; untyped, total functions; a theorem by induction; a false conjecture and its checkpoints; theorems as rewrite rules; `:rule-classes nil` |
| `02-the-method.md` | topics 1 and 3, challenge problem 1 | The Method, twice around: `triple-rev` needs `rev-app`, which needs associativity; orientation of a rule |
| `03-rewrite-rules.md` | topics 2 and 4 | match, relieve, fire; a conditional rule whose hypothesis cannot be relieved (`app-nil` on `(rev x)`); non-equations as rules; a non-recursive function in a left-hand side (`rot`), and disabling it; two rules that loop; normal forms |
| `04-hints.md` | topic 6 | `:do-not-induct` to look; `:induct` with a poor and a good scheme; `:use`, the rule that rewrites its own instance away, and `:in-theory (disable ..)`; `:expand` on a disabled function |
| `05-challenges.md` | challenge problems 2, 3 and 4 (first part) | generalizing a checkpoint (`subsetp-cdr`); a rule whose hypothesis is not relieved (`dupsp-append` until `member-rev`); `iff` rules; an incomplete specification (`collect-once`) |

`typed/` has the same five lessons in typed Canon, for the Rust `canon` and
its waterfall (`node test/lessons.mjs --typed`, in `test/waterfall-gate.sh`).
They keep the steps and questions; where Canon prints something other than
ACL2 they say so, and the outputs they quote are checked against `canon`'s
(blocks marked ```` ```lisp output ````). The differences are listed under P3
in `../docs/plans/0003-waterfall-plan.md`.

Not yet a lesson: the database (topic 5), and the second part of challenge
problem 4 (the loop with an accumulator, about a dozen lemmas).

## Sources

All from the ACL2 manual (links to the Version 8.7 combined manual):

| # | Topic | Notes |
| --- | --- | --- |
| 0 | [The Tours](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____TOURS): Flying Tour, Walking Tour | [00-tours.md](notes/00-tours.md) |
| 1 | [introduction-to-the-theorem-prover](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____INTRODUCTION-TO-THE-THEOREM-PROVER) | [01-the-method.md](notes/01-the-method.md) |
| 2 | [introduction-to-rewrite-rules-part-1](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____INTRODUCTION-TO-REWRITE-RULES-PART-1) | [02-rewrite-rules-1.md](notes/02-rewrite-rules-1.md) |
| 3 | [introduction-to-key-checkpoints](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____INTRODUCTION-TO-KEY-CHECKPOINTS) | [03-key-checkpoints.md](notes/03-key-checkpoints.md) |
| 4 | [introduction-to-rewrite-rules-part-2](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____INTRODUCTION-TO-REWRITE-RULES-PART-2) | [04-rewrite-rules-2.md](notes/04-rewrite-rules-2.md) |
| 5 | [introduction-to-the-database](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____INTRODUCTION-TO-THE-DATABASE) | [05-database.md](notes/05-database.md) |
| 6 | [introduction-to-hints](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____INTRODUCTION-TO-HINTS) | [06-hints.md](notes/06-hints.md) |
| 7 | [introduction-to-a-few-system-considerations](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____INTRODUCTION-TO-A-FEW-SYSTEM-CONSIDERATIONS) | [07-system-considerations.md](notes/07-system-considerations.md) |
| 8 | [introductory-challenges](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____INTRODUCTORY-CHALLENGES) | [08-challenges.md](notes/08-challenges.md) |

The tutorial's own reading order is 1, 2, 3, 4, 5, 6, 7, 8, after the two tours.
Topics 2 to 8 are the numbered steps of topic 1.

The notes were taken from the documentation source of ACL2 8.6
(`books/system/doc/acl2-doc.lisp` and `books/system/doc/tours.lsp`), which is
what the manual pages are generated from. The 8.7 pages linked above were not
compared line by line with it.

Sub-topics the tutorial links to, not yet read for these notes:
`special-cases-for-rewrite-rules`, `equivalent-formulas-different-rewrite-rules`,
`dealing-with-key-combinations-of-function-symbols`,
`generalizing-key-checkpoints`, `post-induction-key-checkpoints`,
`strong-rewrite-rules` and `practice-formulating-strong-rules` (1 to 6),
`specific-kinds-of-formulas-as-rewrite-rules`,
`further-information-on-rewriting`, `frequently-asked-questions-by-newcomers`.

## License and attribution

The ACL2 documentation is by Matt Kaufmann and J Strother Moore, Copyright (C)
Regents of the University of Texas, and is distributed under the ACL2 license,
a 3-clause BSD license: see [LICENSE-ACL2](LICENSE-ACL2). It permits
redistribution and modification provided the copyright notice, the conditions
and the disclaimer are kept, and the names of the copyright holder and
contributors are not used to endorse derived work.

What that means here:

- The notes are summaries in our own words. Formulas, definitions and proof
  scripts quoted from the documentation are marked as such.
- `../test/transcripts/acl2-challenges.lsp` is the challenge problems as a
  test transcript, adapted from the documentation's answers; its header says
  what was changed.
- Any lesson that adapts the documentation's text must say so, and
  `LICENSE-ACL2` stays in this folder.

## What the lessons need from the REPL

Found by running the tutorial's challenge problems
([08-challenges.md](notes/08-challenges.md) has the details):

1. `append`, `member`, `subsetp` and `true-listp` are not built in. Lesson 5
   and the transcript define them first.
2. ~~`rev-append` crashes the prover.~~ Fixed: it now fails with a checkpoint
   that is an instance of associativity of `append`, which lesson 2 uses.
   (ACL2 proves `rev-append` without that lemma; here it must be proved
   first.)
3. ~~A theorem concluding with `iff` is not used as a rewrite rule.~~ Fixed
   2026-11-22: it rewrites its left-hand side where that is the test of an
   `if` (which covers hypotheses, `not`, `and`, `or`) or a rule's hypothesis
   being relieved.
4. ~~`subsetp-reflexive` fails even after its lemma.~~ Fixed 2026-11-22: the
   induction's case split assumed `(member (car x) x)` false, which
   simplifies to `x` false, and that was not used. A variable assumed false
   is now `nil`. An induction hypothesis about `e` is also simplified again
   when a case assumes `e` equal to a term (`member-collect-once`).
   Still unlike ACL2: `dupsp-rev` needs the extra lemma
   `dupsp-append-member` here, where ACL2 gets through by four nested
   inductions.
5. Hints on subgoals other than `"Goal"`, the `:cases` hint, and rule classes
   other than `:rewrite` are not supported (topics 5 and 6).
6. There is no way to inspect the database (`:pl`, `:pe`, `:pbt`), to undo by
   name (`:u`, `:ubt`), or to monitor a rule (`:brr`). 
7. Found while looking for examples for lessons 3 and 4 (2026-11-21):
   - multiplication is barely simplified: `(equal 0 (* 2 0))` is left as a
     checkpoint, and `(equal (+ x x) (* 2 x))` is not proved. The lessons
     avoid `*`.
   - no small theorem was found that *needs* an `:induct` hint, so lesson 4
     shows a poor scheme against a good one instead. With a hint that follows
     `(drop n x)` or `(nth n x)`, the step case is left without a split on
     `(consp x)` and fails, where the prover's own choice (induction on `x`
     as in `len`, then a subgoal induction) succeeds.
   - `(implies (mem e (drop n x)) (mem e x))` fails: after the induction
     hypothesis, `(mem e x)` is not opened because `x` is not known to be a
     cons.
   - two rules that undo each other could overflow the JS stack before the
     rewriter's depth limit. That is now reported as a failed proof
     ("rewriting ran too deep").

What already matches the tutorial well: failed proofs print checkpoints in
ACL2's form, and for problems 1 and 3 they contain the same terms that the
documentation's answers reason from.
