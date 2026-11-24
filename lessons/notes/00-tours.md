# 0. The Tours

Source: [The Tours](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____TOURS)
(`books/system/doc/tours.lsp`). Two sequences of short pages, each ending with
a link to the next.

## Flying Tour: what ACL2 is for

About ten minutes, by its own estimate. It says what ACL2 is for, not how it
works. Its flight plan:

- what ACL2 is, what a mathematical logic is, what a mechanical theorem
  prover is;
- mathematical models in general, then models of computing machines:
  formalizing a model (a typical state), running it, executing it
  symbolically, proving theorems about it;
- what is required: the user's skills, training, and the host system.

Highlights worth keeping for a lesson:

- The same definitions serve three purposes: they run as programs, they can be
  executed symbolically, and theorems can be proved about them. That is the
  reason to model a machine in a programming language that is also a logic.
- On training, the tour expects a talented undergraduate in computer science
  or mathematics to take several weeks to become effective, and says to start
  with toy projects before a grand challenge.

## Walking Tour: one small proof, slowly

The walking tour stays with one example: `app` (list concatenation) and its
associativity. The pages, in the order our transcript follows them
(`test/transcripts/acl2-tours.lsp`):

1. **Common Lisp as the language.** A definition of `app` by recursion on the
   first argument, and its admission (the prover must see that the recursion
   terminates).
2. **Evaluation.** `app` on sample inputs, including inputs that are not
   lists: ACL2 is untyped, every function is total, and types are a matter of
   guards, which are separate from the logic.
3. **The theorem.** `(equal (app (app a b) c) (app a (app b c)))`, with a
   page-by-page walk through the proof: the inductions the terms suggest and
   how one is selected, the base case, the induction step, and each rewriting
   step that simplifies them to true.
4. **A trivial consequence** proved by rewriting alone, using the theorem just
   proved as a rule.
5. **Rules.** Every `defthm` makes a rewrite rule unless told otherwise. The
   page "You Must Think about the Use of a Formula as a Rule" has the point
   the whole tutorial builds on: proving the associativity theorem a second
   time with the equation reversed would make the rewriter loop.
   `:rule-classes nil` proves a theorem without making a rule.
6. **Data.** Numbers, conses, symbols, strings and characters.

## For the lessons

- Lesson 1 can be the walking tour almost as it stands: the transcript already
  runs its examples here, and marks with "adapted:" the few forms that had to
  change.
- The proof walk-through (item 3) is where our REPL differs most: it reports
  the induction it used in one line and does not print the proof. A lesson
  should either describe the steps in prose or show them by proving the base
  case and the step as separate small theorems.
- The reversed-equation warning (item 5) is worth demonstrating; first check
  what this REPL does with a rule and its reverse (its ordered rewriting only
  covers permutative rules).
