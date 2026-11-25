# ADR 0002: Rewrite in Rust, and replace `auto` with specified proof steps

- Status: accepted (design B for proof steps, 2026-11-24)
- Date: 2026-11-24

## Context

The cold-start trials (`docs/trials/2026-11-24/`) found about 40 bugs in the
JS implementation in one day. None were unsound, because mm0-c checks every
proof. They were:

- **Crashes:** 4 (`isConst`, BigInt in JSON twice, an escaping `ProverError`).
- **Hangs and slow proofs:** opening a recursive call simplified its whole body
  first, which is exponential with two recursive calls.
- **Output in the internal encoding:** `car`/`cdr`, `v-xs`, `(cons run ...)`.
- **Completeness gaps:** most of the list. These include free variables,
  `(not P)` rules, hypothesis order, discharge depth, recognizers not opening,
  and orders over several arguments.

The completeness gaps are the part that grows. Each fix adds a heuristic to
`src/prover.js`, about 3,000 lines shared with the ACL2 emulation through
mode flags (`strictOpen`, `rulesBeforeOpen`, `looseOpen`). Twice a Canon fix
broke ACL2 behaviour. Rewriting, discharge, saturation and linear arithmetic
call each other with separate depth limits, so a fix in one moves another.
The guide promises "`auto` stays simple, so its behaviour is easy to
predict"; it no longer is.

The trials also show what the agents needed. Their successful proofs were:

- `(use lemma) (induct)`;
- `(cases rs (case (cons r t) (cases t)))`;
- a lemma they thought of themselves.

The creative work, choosing inductions, splits and lemmas, was already theirs.
`auto` contributed three things:

- definitional unfolding;
- rewriting with the cited lemmas;
- closing what was left by propositional, equality and arithmetic reasoning.

The heuristics beyond those (backchaining through chains of rules,
free-variable search, rewriting hypotheses against each other) are where the
bugs were.

## Decision

1. **Rewrite Canon in Rust**, as a workspace in `cannon-lisp/rust/`. It builds
   a native CLI and a wasm module for the browser.
   - MMB is read and written with `mm0b_parser` from `mm0-rs`, used as a path
     dependency and not modified.
   - mm0-c stays the kernel, an independent checker, run natively by the CLI
     and as wasm in the browser.

2. **Canon only.** The ACL2 and Nqthm emulation (`src/prover.js`, the
   transcripts, the lessons, `nqthm-repl`) stays in JS, frozen, and is not
   ported. That ends the shared-mode coupling.

3. **Logic: keep the current base theory first.** The Rust backend proves
   theorems over `acl2.mm0`, reusing `acl2.mmb`'s lemmas, so the verdict
   path works from the start and the two implementations can be compared on
   the same certificates. Its front end produces a typed core IR, so the
   typed MM0 encoding of ADR 0001 (decision 5) can later replace the backend
   without touching the rest.

4. **Modules with contracts**, each tested on its own:

   | Module | Role |
   | --- | --- |
   | `syntax` | reader and printer of s-expressions, with positions |
   | `elab` | types, elaboration to the core IR, termination |
   | `eval` | the evaluator and random testing |
   | `logic` | the encoding into the base theory's terms |
   | `kernel` | hash-consed terms and proof terms, checked as they are built, written to MMB |
   | `rewrite` | the normaliser: definitional unfolding and cited rules |
   | `decide` | complete procedures with proofs: propositional, equality (congruence closure) and linear arithmetic over `Nat` and `Int` |
   | `steps` | the proof-step interpreter: `induct`, `cases`, `use`, `have` |
   | `report` | stuck reports in Canon syntax |
   | `gate`, `audit`, `ask`, `cli` | the commands |

5. **No general `auto`. Instead, one specified closing step.** Three designs
   were weighed:

   - **A. Explicit steps only** (`unfold f`, `rewrite r`, `split`, `arith`), as
     in a tactic prover without `simp`. Fully predictable, but long proofs, and
     an agent must know each step's exact effect.
   - **B. A specified closing step.** The end of every case runs one procedure
     whose behaviour the guide states completely:
     1. unfold definitions by Canon's rule (a match that picks one branch);
     2. rewrite left to right with the rules cited by `use`, and only those.
        A rule's conditions must close by step 4 alone: no rule chains, no
        free-variable search;
     3. split on the remaining `if` and `match` tests;
     4. close each case by propositional logic, equality and linear arithmetic
        over all hypotheses. These procedures are complete on their fragments,
        so they never "sometimes" work.
   - **C. The current heuristic `auto`**, as in ACL2's waterfall. The most
     powerful and the least predictable.

   **Decided: B, with A's steps available** for what B does not reach. For
   example, `(use (lemma args))` gives a rule's conditions explicitly as an
   instance. Nothing outside the procedure's specification runs. When it
   fails, the stuck case is exactly what is left after step 3, so the report
   needs no guessing. `:simp` and file-wide rules go away; every rule a proof
   uses is cited.

   Some proofs get longer. The trials' proofs already cite their lemmas, so
   most survive as written. Proofs that relied on rule chains cite the
   instances, as the first trial's agents did. The spec cases change to match,
   and each change is listed in the port log.

6. **Tests from the first day.**
   - **Acceptance:** the spec suite (`test/spec/`) drives the CLI and so ports
     as it is, apart from cases changed by decision 5.
   - **A fuzzer** checks the invariants on generated programs and mutations of
     the trial specs:
     - nothing crashes;
     - every check stays within a time budget;
     - every term in a report parses and type-checks as Canon;
     - every `proven` passes `--verdict`.
   - **A benchmark** of standard list and tree theorems with natural proofs is
     tracked as a pass rate.
   - **Budgets:** every proof has a step budget that ends in a report, never a
     hang.

7. **Milestones.**
   1. Workspace, reader, printer, elaborator and types; `canon check` reports
      type errors as the JS does.
   2. Evaluator and testing; `run`, `ask (eval)`, false properties with
      counterexamples.
   3. Kernel: terms, proofs, MMB output over `acl2.mmb`, and mm0-c checking a
      trivial theorem.
   4. Logic encoding, `rewrite`, `decide` and `steps`; the proof cases of the
      spec suite.
   5. Reports, gate, audit, `ask`, `explain`, `guide`; the whole suite.
   6. Fuzzer, benchmark and budgets running in CI; then the browser build.

## Trial (2026-11-25)

Design B was emulated in the JS implementation (`CANON_B=1`), with the guide rewritten to match, and fresh agents ran the three trial specs (`docs/trials/2026-11-25-design-b/`). All three were proven, in 2, 3 and 4 checks. Under the current design the counts were 3 and 5, and merge was not proven. Proofs cite more instances, but the guide's exact rules for when a rule fires replaced guessing. None of the three needed one level of rule chaining, so that question stays open. Two gaps are in scope for milestone 4:

- `:suggest` must offer lemmas;
- reports must be in Canon syntax everywhere, including after a non-recursive def opens on a call's result, and under pair induction.

## Consequences

- An agent can predict exactly what closes a case from the guide, and the
  report shows exactly what was left.
- A Rust rewrite is weeks of work. The JS version stays the reference until
  the Rust one passes the suite.
- Proofs need more citations. The guide's examples and the spec cases change
  with them.
- With complete decision procedures, the hard engineering moves to proof
  production for congruence closure and linear arithmetic. Bugs there show up
  as kernel rejections, not wrong answers.
- One open question remains: whether step 2 may backchain one level, so that a
  rule's condition can be closed by another cited rule. The first fuzz and
  benchmark results should decide it.
