# ADR 0001: A Canon-specific proof core, a typed MM0 encoding, and ACL2 export

- Status: accepted
- Date: 2026-11-24

## Context

Canon aims to be a simple but powerful prover for industrial code that an
agent can learn from one prompt (`cannon-lisp-core.md`, 332 lines). The first
implementation translates Canon into untyped ACL2 events and proves them with
the mini-ACL2 prover inherited from `nqthm-repl` (`src/prover.js`); mm0-c
checks the resulting proofs.

At this point 105 of the 117 feature tests in `test/spec/` pass. The front end
(reader, types, templates, evaluator, testing, gate, stuck reports, audit) is
not the cause of any of the 12 failures. They come from the proof engine and
from the encoding:

| Cause | Cases |
| --- | --- |
| Arithmetic reasoning runs only when the goal is a `<`, so contradictory numeric hypotheses go unnoticed | 6 |
| Interface laws are assumed only at the arguments a proof cites, which breaks induction | 3 |
| No lexicographic measures | 1 |
| `/` and `%` in a proof time out | 1 |
| No detection of a looping rewrite | 1 |

The untyped encoding also adds work Canon doesn't need: recognizer functions
for every type and their lemmas, a special list encoding, `nfix` wrapping of
Nat parameters, and `size` in proofs (ACL2's `acl2-count`) differing from the
evaluator's count of constructors. First-order ACL2 has no direct way to state
an interface law as a "for all" hypothesis.

Finally, whether `auto` closes a goal depends on prover heuristics that the
guide doesn't describe, so an agent can't predict it from the prompt.

## Decision

1. **Keep** the spec, the Canon front end, the gate, testing, audit, the
   stuck reports, MM0 as the final checker, and the language-independent
   test suite.

2. **The proof engine becomes Canon's own core, with a fixed, documented
   scope.** `auto` does exactly this, and the guide says so:
   - expand definitions and apply `:simp` rules;
   - split on cases;
   - check all arithmetic hypotheses for contradictions, whatever the goal;
   - use interface laws as "for all" hypotheses;
   - never start an induction on its own.

   Anything beyond that list is written as an explicit proof step.

3. **Interface laws are quantified hypotheses of the MM0 theorem**
   (`A. a A. b holds law`, using the theory's `al`), instantiated where the
   proof needs them, including inside induction steps. This replaces the
   per-plan instance assumptions.

4. **`size` is defined per type in the logic** and counts constructors, as
   the guide and the evaluator do.

5. **Move to a typed encoding in MM0.** Each Canon datatype becomes an MM0
   sort, with constructors, their injectivity and disjointness, and an
   induction principle generated from the `deftype`. This removes the
   recognizers, the `nfix` wrapping and the `size` mismatch, and makes
   interface laws plain hypotheses over a sort.

6. **Keep the untyped translation as an ACL2 exporter.** Both backends read
   Canon's typed core representation (the elaborator's output), not each
   other's terms. The exporter emits types as recognizer hypotheses (or
   FTY `defprod`/`deftagsum`), interfaces as `encapsulate` with impls
   through `:functional-instance`, and proof steps as hints (`:induct`,
   `:use`, `:cases`, one `defthm` per `have`). ACL2 re-proves from those
   hints; MM0 proofs don't transfer.

7. **Order of work.** Items 2 to 4 first, on the current encoding: they are
   needed by either backend and should make all 117 cases pass. Then the
   typed backend. The final implementation language (it must build to wasm)
   is chosen after the core design settles; the test suite keeps a port
   mechanical.

## Consequences

- An agent can predict what `auto` proves from the guide alone, and stuck
  reports cover the rest.
- **Trust:** the typed encoding makes the generated datatype axioms trusted
  code. Today everything is defined inside the existing ACL2 theory. The
  generator must be small, reviewed, and tied to a conservative-extension
  argument for each `deftype`.
- Two backends to maintain. Spec cases that export a file and, when ACL2 is
  installed, check that it certifies, keep the exporter from breaking quietly.
- Exported proofs replay through ACL2's heuristics and are not guaranteed to
  succeed, though a small `auto` means our hints carry most of each proof.
- The arithmetic conventions already match ACL2 on naturals (truncating `-`,
  `(/ x 0) = 0`, `(% x 0) = x`), so the exporter needs no adjustment there.
- Known shortcuts to remove along the way: the random tester counts tests
  that hit an undefined function or non-terminating recursion as passing,
  and constant multiplication is expanded only for constants up to 16.
