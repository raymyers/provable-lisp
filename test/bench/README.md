# Benchmarks

## IsaPlanner (`isaplanner/`)

The 86 properties of the IsaPlanner set, as TIP (Tons of Inductive Problems) states them, written in Provable Lisp: `defs.provable` holds the definitions and `props.provable` the properties, one `defthm` each, with no hints (`defthm.sh` runs them, below). The transcription is ours. `Nat` is Provable Lisp's built-in `Nat`, so the 21 properties about `+`, `-`, `max` and `min` alone are decided by linear arithmetic, where TIP's unary numbers need induction. `take` and `drop` test `n` first, as TIP's do.

**Before ADR 0003** the properties were `defprop`s, proved by `defproof` steps that `test/bench/run.sh` searched (deleted in M7.2 with those forms; its last results are `isaplanner/results.tsv`). It proved each property on its own, with the release binary and mm0-c's verdict:
- **Tier 1, push-button:** bare `auto`, `(induct)`, `(induct v)` for each parameter, and `(induct (f ..))` for each call on parameters, taking the first the gate proves.
- **Tier 2, following the report:** for each `(cases v)` a stuck report suggests, the same induction with `(case PATTERN (cases v))` at the case the report shows.

Nothing is cited, so no lemma is used in either tier. "Proven" means the gate proved it and the kernel accepted the certificate.

**Results** (`isaplanner/results.tsv`, 2026-11-27): 73 of 86 in about 56 seconds of wall time for the whole run.

| | Properties |
| --- | --- |
| Tier 1 | 67: 35 by `auto` (21 of them arithmetic), 26 by `(induct)`, 6 by inducting along a call |
| Tier 2 | 6: p49, p51, p60, p61, p63, p64, each by the split its report suggests |
| Open | 13: p20, p52, p53, p57, p58, p72, p73, p74, p78, p82, p83, p84, p85 |

The 13 open ones need a lemma or an induction hypothesis at other arguments, which the old closing step never invented. They are the problems that the literature's provers also solve only by lemma discovery.

**Tier 3, cold-start agents** (`isaplanner/agents/`, in the old forms; `lemmas/A.provable` and `lemmas/B.provable` are their lemmas as `defthm`s): the 13 went to two fresh agents, each with only the guide, its `SPEC.provable` (the definitions and its share of the properties) and the binary. Both reached SPEC-PROVEN with the kernel's verdict; the proofs were rechecked outside their runs.

| Agent | Properties | Checks | Lemmas it wrote |
| --- | --- | --- | --- |
| A | p20, p52, p53, p72, p73, p74, p78 | 5 | 15, as `len-insort`, `count-insort`, `sorted-insort`, `rev-drop`, `rev-take` |
| B | p57, p58, p82, p83, p84, p85 | 3 | 4, as `zip-nil-right`, `len-rev`, `zip-append-eq` |

So all 86 prove: 73 with no thought, 13 with an agent's lemmas in at most 5 checks.

**Friction the agents reported** (about the old proof steps):
- [x] `have` did not see the property's `implies` hypothesis (B, p85). *Fixed: a have is proved under the case's tests and the property's hypotheses.*
- [x] `ask (plan ..)` for a def that tests a number before its match (`take`, `drop`) showed one case, `_`, with no `:where`, and named `t` that no pattern binds (A and B). *Fixed: each case shows the test as `:if` and the match as `:where`, and the guide says how to write it.*
- [x] `auto` did not rewrite `(- m n)` to `m` inside a call when the hypotheses force `n` to 0 (B, p57). *Fixed: two calls of one function are equal when their arguments differ only in numbers the arithmetic shows equal; B's p57 now proves without its `have`.*
- [x] `?` directly under `induct` was rejected (E020) with no hint (A). *Fixed: the error says the step goes inside a `case` and points at `plan`; so does the guide.*
- [ ] Reports print Int and Nat subtraction the same way (A).
- [ ] `:looped (len-rev drop-all)` with no detail of the cycle (A).
- [ ] No way to annotate a literal's type, as `nil` in a property (B).

## Converting to `defthm` (`to-defthm.mjs`)

`defprop` + `defproof` to `defthm` (ADR 0003, plan task P1), for files in the old forms, which `provable` now rejects (agents A and B, the trials in `docs/trials/`). The file and the `.provable` files it imports by relative path are converted together; a theorem goes where its proof was. Steps that map become ACL2 hints on `"Goal"` (`(induct (f x))` to `:induct (f x)`, `(cases e)` to `:cases (e)`, an instance in `use` to `:use ((:instance thm (v term)))`, a bare name to nothing, since proved theorems are rules); the rest is listed on stderr as needing a person, with the reason, and the old proof is kept above the theorem as a comment. `--bare` drops the hints. A proof that needs a person gets no hints (a partial `:induct` there did worse than the waterfall's own choice).

```sh
node test/bench/to-defthm.mjs [--bare] -o OUT test/bench/isaplanner/agents/A/PROOF.provable
node test/to-defthm.test.mjs   # converts agent A's proof and checks it (in the full gate)
```

## Store goals (`store/`)

Goals from the program-sized trial (`docs/trials/2026-11-27-store/`) that need no lemma of their own: the node count and in-order list after AVL rebalancing (the latter citing `append` associativity), an `if` inside a hypothesis, and record eta. `goals.provable` states them in Provable Lisp, as `defthm`s, and `acl2.lisp` the tree and `if` goals in ACL2.

| | Provable Lisp | ACL2 8.6 |
| --- | --- | --- |
| Before (commit 4ce5b68d) | `cnt-bal` and `tl-bal` out of steps (also at 100 times the budget), `if-hyp` stuck | all proven |
| Now | all five proven with the kernel, about 1.4 s | its three proven, about 12 s |

## A compiler pass over a mutual family (`compiler/`)

Pass 01 (`remove-one-armed-if`) of tiny-verified-compiler's FTY family (`compiler/fty-family/family.lisp` and `01-remove-one-armed-if.lisp`), ported to Provable Lisp (plan M9.4): the expression family (one `Expr` type for every language, nested through `(List Expr)` and `(List (Bind Expr))`), the language predicate as a mutual group (`expr-in`, `exprs-in`, `binds-in`; a language is a list of `Flag`s), the pass as a mutual group (`sroai-expr`, `-exprs`, `-bindings`), its theorem as a mutual group of three theorems (the output keeps the input's flags and adds `no-one-armed-if`, for a language without `primcalls`), and `l1-of-remove-one-armed-if-family`. Names, symbols and primitive operations are `Nat`s, the flags an enumeration, `member` a small def.

All 25 theorems prove with mm0-c's verdict, in about 5 s. The one hint is ACL2's: `:expand ((expr-in lang e))` on the pass theorem about expressions (the language predicate's first test, the node's own flags, depends on `lang`, so Provable Lisp's unfolding rule keeps the hypothesis closed, as ACL2's does). ACL2's other hints are not needed: its `:expand` of the pass's own calls and the constructor lemmas' `:expand` and `:in-theory (enable src-node-in)` (a non-recursive def opens in Provable Lisp unless disabled). Unlike the benchmarks above, this one has hints.

## A compiler to a stack machine (`stack/`)

A user's file (`compile.provable`): arithmetic expressions evaluated through `Maybe` by a higher-order `lift-maybe` with `plus-op`, `minus-op` and `multiply-op`, a stack machine `eval-stack-inst` (its `s-plus` adds in the order opposite to `plus-op`'s), `compile`, an induction scheme `compile-ind`, and the theorems `compile-append` (with `:induct (compile-ind st e s p)`) and `compile-correct` (no hints). Every theorem proves with mm0-c's verdict, in about half a second; baseline `all`. They needed the type of a call's fields (the value of `(eval-aexp st a)` is a Nat), the type lemma of a def built on a higher-order one (`eval-aexp` through `lift-maybe`'s body), a product of Nats being a Nat, and sums and products in one order inside constructor arguments. The file's command evaluator `eval-com` is left out: it does not terminate as written, and with fuel its `seq` case (a recursive call in the test of a match that governs another call) is not admitted by a Nat measure yet.

`compile-nested.provable` is the same file with `eval-aexp` written with nested matches on the operands' values instead of `lift-maybe`; the same lemmas prove `compile-correct`; baseline `all` (`stack-nested`).

## Generalization (`generalize/`)

Theorems ACL2 proves with no helper lemma, by destructor elimination, cross-fertilization with the induction hypothesis and generalization in a nested induction (plan 0003, M5): `(rev (rev xs)) = xs`, and `len`, `sum`, `count`, `elem` of `(rev xs)` without the lemma about `append`. `rev.provable` states them in Provable Lisp, each `:rule-classes nil` so that none helps another; `acl2.lisp` in ACL2, and `acl2.out` is ACL2 8.7's transcript (all five proven). M5 is done when all five prove here; baseline `baseline/generalize.tsv`.

## The `defthm` benchmarks (`defthm.sh`, ADR 0003)

What the committed waterfall proves with no hints, each proof checked by mm0-c. `test/waterfall-gate.sh` runs them against `baseline/*.tsv` (a ratchet: a theorem listed `proven` may not stop proving, and a baseline that is just `all` requires every theorem to prove; `--bless` rewrites the baselines when more proves).

```sh
test/bench/defthm.sh iso  test/bench/isaplanner                 # each property alone in its file: no other theorem is a rule
test/bench/defthm.sh cum  test/bench/isaplanner                 # all in one file, in order: earlier theorems are rules (NORULE=p04,p52,p53 get :rule-classes nil: as rules they loop, their right side holding an instance of the left)
test/bench/defthm.sh file test/bench/isaplanner/lemmas/A.provable  # one file of defthms (also lemmas/B.provable, store/types.provable, generalize/rev.provable, compiler/01-remove-one-armed-if.provable, stack/compile.provable, stack/compile-nested.provable)
PROVABLE_WF_DEBUG=1 test/bench/defthm.sh iso test/bench/isaplanner # the third column says how each was proved
```

Output: one tab-separated line per theorem (name, `proven`/`open`/`false`/`rejected`, how), then a count on stderr. `TIMEOUT` (seconds per file, default 60) bounds each run.

## Statement variants (`variants/`)

A measure of how much the proof search depends on the way a statement is written. `variants/run.mjs` rewrites each theorem of the benchmarks into equivalent forms (the conclusion's sides exchanged, hypotheses reordered or curried, variables renamed, parameters reversed, `+` and `*` commuted, order relations flipped or negated, a true hypothesis added, the conclusion under `(not (not ..))`, the contrapositive) and checks each one. A variant should prove where the theorem does. With `--defs` the definitions are rewritten too (`match` cases reversed, `if` tests negated, pattern variables renamed).

```sh
node test/bench/variants/run.mjs                              # the default targets (about 2 minutes, 1024 variants)
node test/bench/variants/run.mjs test/bench/isaplanner --only contrapos,not-not --keep /tmp/v   # one target, two variants, files kept
node test/bench/variants/run.mjs --bless                      # rewrite variants/known.tsv
```

Output: one line per variant that does not prove where its theorem does (target, variant, theorem, result). `variants/known.tsv` lists the known ones (4 as of 2026-12-01, from 25 before that day's fixes); the exit status is 1 when a line is not in it. It is not part of `test/waterfall-gate.sh`.

## Suggestions (`suggest/`)

Failing theorems with a known missing lemma (40 cases, made by deleting a helper lemma from files that prove), to measure `:suggest` and `provable advise`: whether a suggestion is the deleted lemma, whether accepting the first one proves the theorem, and whether three rounds of that prove the file. See `suggest/README.md`. The gate runs a subset, against `baseline/suggest.tsv`.
