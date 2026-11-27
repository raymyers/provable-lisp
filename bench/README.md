# Benchmarks

## IsaPlanner (`isaplanner/`)

The 86 properties of the IsaPlanner set, as TIP (Tons of Inductive Problems) states them, written in Canon: `defs.canon` holds the definitions and `props.canon` the properties, one `defprop` each. The transcription is ours. `Nat` is Canon's built-in `Nat`, so the 21 properties about `+`, `-`, `max` and `min` alone are decided by linear arithmetic, where TIP's unary numbers need induction. `take` and `drop` test `n` first, as TIP's do.

```sh
bench/run.sh bench/isaplanner > results.tsv
```

`run.sh` proves each property on its own, with the release binary and mm0-c's verdict:
- **Tier 1, push-button:** bare `auto`, `(induct)`, `(induct v)` for each parameter, and `(induct (f ..))` for each call on parameters, taking the first the gate proves.
- **Tier 2, following the report:** for each `(cases v)` a stuck report suggests, the same induction with `(case PATTERN (cases v))` at the case the report shows.

Nothing is cited, so no lemma is used in either tier. "Proven" means the gate proved it and the kernel accepted the certificate.

**Results** (`isaplanner/results.tsv`, 2026-11-27): 73 of 86 in about 56 seconds of wall time for the whole run.

| | Properties |
| --- | --- |
| Tier 1 | 67: 35 by `auto` (21 of them arithmetic), 26 by `(induct)`, 6 by inducting along a call |
| Tier 2 | 6: p49, p51, p60, p61, p63, p64, each by the split its report suggests |
| Open | 13: p20, p52, p53, p57, p58, p72, p73, p74, p78, p82, p83, p84, p85 |

The 13 open ones need a lemma or an induction hypothesis at other arguments, which `auto` never invents (guide, Proofs). They are the problems that the literature's provers also solve only by lemma discovery.

**Tier 3, cold-start agents** (`isaplanner/agents/`): the 13 went to two fresh agents, each with only the guide, its `SPEC.canon` (the definitions and its share of the properties) and the binary. Both reached SPEC-PROVEN with the kernel's verdict; the proofs were rechecked outside their runs.

| Agent | Properties | Checks | Lemmas it wrote |
| --- | --- | --- | --- |
| A | p20, p52, p53, p72, p73, p74, p78 | 5 | 15, as `len-insort`, `count-insort`, `sorted-insort`, `rev-drop`, `rev-take` |
| B | p57, p58, p82, p83, p84, p85 | 3 | 4, as `zip-nil-right`, `len-rev`, `zip-append-eq` |

So all 86 prove: 73 with no thought, 13 with an agent's lemmas in at most 5 checks.

**Friction the agents reported**, still open:
- `have` does not see the property's `implies` hypothesis (B, p85); the guide says it proves its term "under the current case's hypotheses".
- `ask (plan ..)` for a def that tests a number before its match (`take`, `drop`) shows one case, `_`, with no `:where`, and names `t` that no pattern binds (A and B).
- `auto` did not rewrite `(- m n)` to `m` inside a call when the hypotheses force `n` to 0 (B, p57), and the report suggested nothing.
- `?` directly under `induct` is rejected (E020); the guide's table does not say it must be inside a `case` (A).
- Reports print Int and Nat subtraction the same way (A).
- `:looped (len-rev drop-all)` with no detail of the cycle (A).
- No way to annotate a literal's type, as `nil` in a property (B).

**What the benchmark found in the prover** (fixed before the results above):
- `(drop n nil)` did not open: an undecided top test blocked the def though every call under it was under a test decided false.
- Two sums that differed only in how they were negated, `(- n (+ 1 k))` and `(+ n -1 (- k))`, were different terms inside a call's arguments.
- Stuck reports named the wrong variable to split, or none, for a def whose match is under an `if` or nested in another match's clause (`drop`, `zip`).
