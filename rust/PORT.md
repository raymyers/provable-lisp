# Rust port: plan and log

The plan is ADR 0002 (`../docs/adr/0002-rust-rewrite-and-proof-steps.md`), decided as design B and confirmed by the 2026-11-25 trial. This file tracks the work: what is done, what is next, and every place the Rust version deliberately differs from the JS one.

Run the spec suite against the Rust binary:

```sh
export PATH="$(rust/toolchain.sh):$PATH"
(cd rust && cargo build)
CANON=$PWD/rust/target/debug/canon node test/spec.mjs
```

## Done

| Milestone | Modules | State |
| --- | --- | --- |
| 1. Reader, printer, types, elaborator | `syntax`, `types`, `elab` | Same checks, codes and messages as the JS |
| 2. Evaluator and testing | `eval`, `testing`, `gate`, `ask`, `docs` | Same RNG and draw order, so the same counterexamples; `run`, `ask (eval/test)`, `explain`, `guide` |
| 3. Kernel | `kernel`, `verify`, `build.rs` | Base theory via `mm0b_parser`; checked theorem application; conversion by unfolding; own MMB writer; mm0-c accepts new theorems and rejects a changed statement |
| 4a (most) | `logic`, `proofs` | Encoding of numerals, tags, constructors, patterns and primitives. Non-recursive defs with their `eqd` lemmas. Structurally recursive defs by `wfrec`, with their `_def` equation proved. mm0-c accepts lists, trees, records in lists, nested patterns, a three-constructor tagged type, and recursion on one argument while another changes. Type predicates (`p_List_Nat` ..). **Lexicographic defs** (no single argument shrinks): the orders of two, then three arguments' sizes are tried, the measure the ordinal `(CONS (CONS .. (CONS 1 c1) ..) cn)` (lemmas `lex_ordp`, `lex_lt_car`, `lex_lt_cdr`, `ord_lt_m` added at the end of `theories/acl2.mm1`). **`:measure e`**: the measure `ACL2_COUNT (nfix e)`, every parameter fixed by its type in the body (`(IF (p v) v d)`, `d` a value of the type, as the JS's `fixTerm`), one obligation theorem per call. Still to do in 4a: `size`, `/` and `%`, function and interface parameters, strings. |
| 4b–4e (most) | `prover`, `linear`, `proof`, `gate` | **Closing step**: built-in rules; context equations; cited rules (equations rewrite, other conclusions decide tests and close goals, inequalities are linear facts; conditions relieved with cited rules off); defs by Canon's rule (only constructor tests guard); case splits (`IF` branches, `IF`s inside a term, `(IF a b NIL)` as a conjunction); constructor facts (injectivity, `cons ≠ nil`); contradictory facts. **Arithmetic** (`linear.rs`, the JS `linear.js`): normal forms of sums, Fourier–Motzkin with a replayed certificate, integer tightening, disequality splits, trichotomy, numeral × term; `ACL2_NUMBERP`/`INTEGERP`/`FIX` of numbers. **Type lemmas** inferred by induction for recursive defs (numbers, Nat/Int, datatypes). **Induction** following a def or a type predicate, generalising other changing arguments, with cited `(ih ..)` at changed arguments. **Proof steps**: `use` (rules, instances), `induct` (`x`, `(f ..)`, default), `cases`/`case` (`:if`), `have`, `?`, `todo`; hypotheses assumed (simplified first), instances and IHs as facts. **Gate**: proven/open/blocked lines, `:uses`, `--verdict` (mm0-c on the session's MMB), `-o CERT`. Every spec case that proves is accepted by mm0-c. **Nat recursion** (counting down): admitted with the measure `(nfix n)`, Nat parameters fixed in the body, each call's decrease a theorem proved by the closing step; induction following such a def proves `count(arg) < count(x)` by the closing step. Non-recursive defs inside a cited rule's left side are held (not unfolded) while it is cited. **Termination items**: a def's `f.measure.k` items are proven when it is admitted (listed for a def with its own `:measure`, or when admission fails), open (E030) when it cannot be shown to terminate, blocked on the lemmas its obligations' defproof cites (`(use lemma ..)`, proved first and used as the obligations' rules); a property calling an unadmitted def is blocked on its measure items. **Induction following a lexicographic def**: `meas_ind` on the argument tuple, with each case's IH at the calls the order shows smaller; type lemmas of such defs the same way. Type lemmas of a Nat or Int result are tried with no conditions first (so a generic def's, like `len`'s, applies at any list). A type lemma's condition that is no fact (`(p_List_Nat (list 1 2 3))`) is tried by the closing step, rules off, when the arithmetic fails without it. Not yet: induction following a def with its own `:measure`, function and interface parameters, `size`, `/`, `%`, strings, reports in Canon syntax (4f), `ask` queries, `audit`. |

The spec suite passes 107 of 161 against the Rust binary (56 before the prover), in about 17 seconds.

## Milestone 4: proofs (design B)

The logic is `acl2.mm0`: untyped ACL2 objects. Canon uses only part of it: integers, conses, symbols as constructor tags, and Bool as `T`/`NIL`. Port only that part. The JS references are `src/canon/prover.js` (the encoding), `src/prover.js` (`defn`, the simplifier, `induct`) and `src/logic/acl2.js` and `src/logic/linear.js` (arithmetic).

| Step | What | JS reference | Done when |
| --- | --- | --- | --- |
| 4a | **Encoding and definitions.** Canon IR to logic terms: numerals (unary `ONE`/`BINARY_PLUS`), tags (symbols), constructors (tagged conses, or nil/cons for two-constructor types), patterns as `IF` tests, Nat `-`, `/` and `%`, recognizers. Non-recursive defs as MM0 `def`s with an `eqd` congruence lemma; recursive defs as `wfrec` with a structural `ACL2_COUNT` measure and a proved defining equation `F_def`. | `canon/prover.js` `term`, `prim`, `matchTerm`, `recognizer`, `fn`; `prover.js` `defn`, `addEqd`, `tuple`, `proj`, `substEq`, `congr` | mm0-c accepts `len`, `append` and a Tree def with their `_def` equations |
| 4b | **Proof contexts.** The hypotheses `G` and facts with proofs `G -> fact`; assuming a test; saturation of facts (`an` elimination, `IF` facts, equations). | `prover.js` `Context`, `assume`, `saturate`, `complete` | Unit tests closing propositional goals |
| 4c | **The normaliser.** Step 1 of the closing step: unfold by Canon's rule (one branch picked, guard tests decided cheaply first); built-in rules (`IF`, `EQUAL`, `CAR`/`CDR` of `CONS`, constructors distinct); step 2: cited rules only, conditions closed by 4d alone. | `prover.js` `simp1`, `root`, `simpIf`, `applyRule`, `undecidedGuard` | `(len (cons h t))` normalises; `(len t)` does not |
| 4d | **Decision procedures.** Propositional logic by case splits on contexts; equality; linear arithmetic over integers by Fourier–Motzkin with proofs. | `logic/linear.js` | Fuzzed against evaluation on random goals |
| 4e | **Proof steps.** Properties as theorems (type hypotheses, then the body); `use` (rules and instances), `induct` (structural on a variable, or following a def), `cases`/`case`, `have`, `?`, `todo`; measure obligations. | `canon/proof.js`; `prover.js` `induct` | The proof cases of the spec suite, with spec changes listed below |
| 4f | **Reports.** Stuck reports in Canon syntax everywhere (`:where`, decoded terms, including after a non-recursive def opens on a call's result), `:suggest` with lemmas, the IH shown. | `canon/decode.js`, `canon/proof.js` `stuck` | The feedback cases |

## Deliberate differences from the JS

- **The last match case of a tagged type is tested** (`(IF test body NIL)`). The JS leaves it untested, and so cannot admit any recursive def whose last case takes apart a tagged type with three or more constructors, such as an expression evaluator: its recursive calls there are not under a test that the value is a cons. (A JS bug; no trial hit it.)
- **Unfolding guards:** a recursive def's outermost test must be decided for it to open, whatever its form; inside a decided match case, only constructor tests guard (an `if` there does not). The limit of three nested openings of one def does not apply to a call on values (no variables): an admitted def's evaluation ends.
- **Testing:** random tests recurse at most 2000 deep (the evaluator's limit is 20000), and testing a property stops after 20 cases in a row that say nothing (out of steps, too deep, an undefined function). The JS hits a native stack overflow much sooner; without this a looping def (`bad` in `non-terminating-def-gives-no-equation`) took two minutes to test.
- **Lexicographic measures** are `(CONS (CONS 1 c1) c2)`, not the JS's `(CONS (+ 1 c1) c2)`: every level is then the same shape, with one lemma for each.
- **Patterns:** a name appearing twice in a pattern is an error (E011). The JS check never fired.
- **MMB output:** written by our own writer. `mm0b_parser`'s `Mm0Writer` records new theorems' names in the term-name table.
- **mm0_util:** the `lined_string` feature is on, since `mm0_util` does not build for wasm32 without it.
- **Design B** (milestone 4): no `:simp`; rules only when cited; no rule chaining in conditions (generated type lemmas excepted); no free-variable search; no rewriting of hypotheses against each other. These spec cases will change, each listed here when it does:
  - `simp-rule-applies-in-its-file`, `use-opts-in-across-files` (`:simp`)
  - `rule-binds-hypothesis-only-variable`, `rule-fires-on-earlier-hypothesis`
  - `auto-reports-loop`, `stuck-report-near-miss`, `suggested-lemma-is-not-trivial`, `stuck-report-suggests-split-on-condition`
  - `merge-proves`, `merge-with-measure-proves` (the proofs cite instances, as the design-B trial's agent wrote them)
