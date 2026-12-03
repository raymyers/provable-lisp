# 1. Introduction to the theorem prover: The Method

Source: [introduction-to-the-theorem-prover](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____INTRODUCTION-TO-THE-THEOREM-PROVER).
This is the hub page: it gives the model of the prover, states The Method, and
sends the reader to topics 2 to 8 in order. It assumes both tours.

## The model

- A goal is proved by breaking it into subgoals with built-in **proof
  techniques**. The **simplifier** takes the propositional structure apart
  into cases and rewrites subterms; **induction** splits a goal into base
  cases and induction steps.
- Behaviour is governed by a **database of rules** made from axioms,
  definitions and proved theorems. Each rule is enabled or disabled; only
  enabled rules are seen.
- The user guides the prover mostly by choosing **lemmas** to prove. Each
  proved theorem becomes a rule (unless told otherwise), and the user decides
  what kind. So the question a user works on is: which lemmas does the prover
  need?

## The Method

1. Give the prover the conjecture.
2. It usually fails (or is interrupted), and prints **key checkpoints**.
3. Look at the checkpoints and decide what known fact would help.
4. State that fact as a formula, and decide what rule it should become.
5. Prove that formula by the same method.
6. Start again from step 1.

Points the page makes about it:

- It is troubleshooting: the prover picks the strategy and the user helps with
  subgoals. It fails when the prover's strategy is wrong for the theorem. The
  sign is checkpoints that raise issues which feel irrelevant.
- A checkpoint showing something unexpected is either a case the user had not
  thought of, or evidence that the prover is on a different proof from the
  user's.
- Planning the main lemmas beforehand, when possible, is better, and becomes
  part of using The Method.
- Read the key checkpoints at the end of a failed attempt. Most users do not
  read the output of successful proofs, or the output while a proof runs.

`defthm` takes a name, a formula, and optionally `:hints` (how to prove it) and
`:rule-classes` (what rule to make of it). There are over a dozen kinds of
rule; the common one is the rewrite rule.

The page also recommends *Computer-Aided Reasoning: An Approach* (Kaufmann,
Manolios and Moore, 2000) for exercises.

## For the lessons

- The Method is the spine of the course. Every later lesson can be framed as
  one of its steps: reading checkpoints (3), making rules (2, 4), the database
  (5), hints (6).
- Our REPL supports the loop directly: a failed `defthm` prints checkpoints,
  and the editor re-runs the buffer, so "start again" is automatic.
- A first exercise that needs exactly one lemma: challenge problem 1
  (`triple-rev`), see [08-challenges.md](08-challenges.md).
