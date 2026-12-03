# 3. Key checkpoints: what to ask

Source: [introduction-to-key-checkpoints](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____INTRODUCTION-TO-KEY-CHECKPOINTS).

A failed proof prints key checkpoints of two kinds: those reached **before an
induction**, and those **under a top-level induction**. Deeper ones are left
out on purpose. The advice is to pick one checkpoint before induction, perhaps
the simplest looking, and ask the questions below.

## The questions

1. **Is it a theorem?** If not, reconsider the original conjecture in the
   light of this special case.
2. **Can it be simplified?** Look for a combination of function symbols that a
   simpler fact would remove. Do not ask "how do I prove this?" before the
   checkpoint is in its simplest form.
3. **Is that simpler fact already in the database?** If it is, ask why it was
   not used. Four reasons:
   - it is disabled;
   - its left-hand side does not match the target;
   - it is an `iff` rule and the target does not occur propositionally;
   - its hypotheses cannot be relieved here: they ask too much, or the
     conjecture is missing a hypothesis, or rules are missing that would prove
     them.
4. **If the fact is not known, prove it**, as a rule that will be used, by The
   Method.
5. **Otherwise, is it a formula to prove by induction?** Then it must be
   general, because the induction hypothesis is an instance of the formula
   itself. That the prover found an induction does not mean the formula is
   general enough. Ask whether it is a special case of something more general,
   and if so prove that.
6. **If it is right for induction, was an induction done?** If there are no
   checkpoints after induction, find out why not.
7. **If one was done, was it the right one?** Each post-induction checkpoint
   should be a natural special case of the theorem. If the case analysis looks
   wrong or induction hypotheses are missing, look at the scheme used.
8. **If the post-induction checkpoints look plausible**, ask these questions
   of each of them, simplest first.

After any fix: **start the main proof again**. Do not go back to the old
checkpoints; get new ones from the improved database.

## Two more signs

- **A checkpoint is unexpectedly complicated**, with low-level detail or
  symbols that should not be in this proof. Consider disabling something: the
  definition of a function whose lemmas are all proved, or a lemma meant for
  another proof.
- **The prover goes silent.** Interrupt it. It is either in a rewrite loop or
  in a combinatorial explosion of cases.

## For the lessons

- This page is a checklist, and works as a handout next to an exercise.
- Our REPL's messages map onto it. A failure that ends with "induction on ..."
  lists checkpoints under that induction; `:hints (("Goal" :do-not-induct t))`
  shows the checkpoints before induction.
- Question 3's "why wasn't it used" has no tool here (ACL2 has `:brr` and
  `:pl`). Reasoning it out by hand is the only way for now.
- A worked example of question 3, fourth reason, is challenge problem 3: the
  rule `dupsp-append` matches but its hypothesis cannot be relieved until
  `member-rev` is proved.
