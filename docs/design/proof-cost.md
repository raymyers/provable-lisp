# The cost of checked proofs, and options to reduce it

- Status: options, not decided
- Date: 2026-11-27

## Context

Provable Lisp's prover is untrusted. Soundness rests on the base theory (`acl2.mm0`,
embedded by `src/provable/src/kernel.rs`) and on `mm0-c`, which checks every proof.
This is the de Bruijn criterion, and it is what Milawa set out to achieve for
an ACL2-style prover; there, too, the concern was ACL2's implementation (a
very large Lisp program with no small checker), not its axioms.

The price, compared with ACL2, falls in three places:

1. **Proof construction.** Each rewrite, case split and arithmetic step builds
   an MM0 proof term. This costs prover time and memory, and every heuristic
   needs proof generation written for it.
2. **Ground computation.** ACL2 evaluates ground terms by running compiled
   Lisp. MM0 has no computation in the checker: it only matches and
   substitutes, and definitions unfold only by explicit proof steps. So
   evaluating `(f v)` here means a proof whose size grows with the
   computation. Running a program on real data (as in
   `docs/trials/2026-11-27-store`) pays this in full. Binary numerals
   (`B0`/`B1`) help arithmetic but do not change how the cost grows.
3. **Checking.** `mm0-c` is fast per step, so this is usually the cheap part,
   but it grows with proof size and so inherits the cost of 2.

Not all of this is a loss: since the prover is untrusted, heuristics can be
aggressive or experimental without risk to soundness, where in ACL2 a
simplifier bug is a soundness bug. ACL2's main speed-up, executing raw Lisp
in place of the logic, is also where its soundness bugs have clustered.

Already in place:

- sharing of repeated terms and subproofs within one proof
  (`PROOF_TERM_SAVE` / `PROOF_THM_SAVE` in `kernel.rs`);
- the certificate pattern for linear arithmetic: `linear.rs` searches for a
  Farkas combination by Fourier–Motzkin elimination, unverified, and replays
  only the certificate as a proof.

## Options for ground computation (2)

From cheapest to most invasive.

### A. Do not prove what only needs to run

Provable Lisp already runs properties in the evaluator for random testing. A
concrete run can stay a test result, reported as "evaluated, not checked",
and become a theorem only when asked for. Many uses of computation never need
to be theorems. Free, and the trusted base is unchanged.

### B. A session-wide evaluation cache

Proof sharing today is within one proof. A table keyed by (function, argument
values) would emit each `f v = w` once, as a local lemma, and later uses would
cite it in one step. Recursive evaluation revisits the same subcalls often
(tree operations on shared subtrees, recursion that recomputes `len`). There
is no such cache in the prover now. Probably the best next step.

### C. Faster primitive rules in `acl2.mm1`

Proofs are untrusted, so shortcut rules can be added freely:

- one-step rules for `IF` on a literal test;
- digit-by-digit tables for addition, comparison and multiplication over
  `B0`/`B1`, so numeral arithmetic takes about one step per bit;
- precomputed distinctness of the symbols and constants in use. Today
  `ground_ne` (`prover.rs`) derives these structurally, and symbol
  distinctness through the intern axioms is costly.

This lowers the cost per step several times over; the growth with the data
is unchanged. Add rules one by one where profiling points.

### D. A general lemma instead of a computation

When a computation walks a large concrete structure, an induction lemma (for
example, that `put` keeps a tree balanced) and one instantiation replace work
proportional to the data with a constant. This is how verified-software
projects avoid evaluation. In Provable Lisp it is mostly proof style, which the guide
can encourage, plus the prover preferring cited lemmas over unfolding when
the arguments are large.

### E. Trust a computation step

Extend `mm0-c`, or add a separate checker beside it, that evaluates ACL2
primitives on ground terms, as Coq's kernel reduction and ACL2's execution
do. This is the only option that makes heavy computation cheap, but it puts
an evaluator in the trusted base, which is where ACL2's soundness bugs came
from. The principled form is a separately verified evaluator (for example,
compiled by CakeML and proved against the MM0 semantics): a research-sized
project.

Milawa's answer, reflection (prove a stronger checker sound once, then run
it), does not carry over directly: Milawa's checker is a Lisp program that
can run the verified extension, while an MM0 proof of an evaluator's
correctness still needs the evaluation steps written out to be used.

## Options for proof construction (1) and checking (3)

- **Certificates.** Apply the `linear.rs` pattern to more procedures: search
  without proof, replay only the answer.
- **Derived rules.** A larger library in `acl2.mm1`, so each heuristic emits a
  few large steps instead of many small ones.
- **Cached base checking.** Check the base once and cache it by hash, rather
  than on every run. This adds a small amount of trust in the cache.
- **Split checking.** Check per file, in parallel. `mm0-c` is fast enough that
  this matters only at large scale.

## Recommendation

A and B first: cheap, and the trusted base is unchanged. C as ongoing work,
driven by profiling. D in the guide. E not until measurements show A to D are
not enough.

## Measurements to take first

On the AVL-store trial and the IsaPlanner benchmark:

- the number of evaluation steps;
- how many repeat an earlier call (what B would save);
- time spent building proofs against time in `mm0-c`.

## Related: soundness gaps the cost work should not widen

The same review found that the larger risk to soundness is not the axioms
but the meaning of what is checked:

- Nothing ties a `proven` gate line to a public `.mm0` theorem with the
  expected statement (`gate.rs`): `SPEC-PROVEN` under `--verdict` means the
  untrusted prover said so and `mm0-c` accepted the file.
- Without `--verdict`, `SPEC-PROVEN` rests on the Rust prover alone.
- The Provable Lisp-to-ACL2 translation (encodings, recognizer hypotheses, interface
  laws as hypotheses) is untrusted, and a wrong or always-false recognizer
  makes a theorem vacuous.
- The ACL2 axioms are a hand transcription; the symbol and package axioms
  are the likeliest place for an error.

Checks worth adding: require and print the statement of each proven
property's theorem in the verdict; check that the generated `.mm0` is the
base followed only by `def`, `term` and `theorem`; compare the translated
definitions and recognizers with the evaluator on the tester's inputs; test
the base axioms on concrete objects against an executable model.
