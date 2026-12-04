# The suggestion benchmark

Failing theorems with a known missing lemma, to measure `:suggest` and
`provable advise` (docs/language.md, Feedback: Suggestions; Advice).

**The corpus** (`cases/`, `cases.tsv`) is made by `make.mjs` from files that
prove: for each lemma, the file up to a later theorem that needs it, with the
lemma deleted (and the other theorems that needed it). A case is kept only if
the theorem proves again with the lemma put back, with mm0-c's verdict. At
most two cases a lemma. The sources:

- `textbook/`: `add-comm` over a `MyNat` (the user's report) and the other
  lemmas of `add` and `mul`; `rv`, `ln` and `app` (the guide's), `rv-rv` by
  its lemmas with fertilization and generalization ruled out; the term
  language `Tm` (small steps against big steps, its key lemma
  `big-step-small-step`), also with fuel and a result type;
- `apps/web/examples/rle.provable` (`decode-encode` without `decode-push`), `sort.provable`, `merge.provable`;
- the IsaPlanner lemma files `isaplanner/lemmas/A.provable` and `B.provable` (the
  agent trials' lemmas, `isaplanner/agents/`, as defthms);
- the store benchmark `store/types.provable`;
- two spec ports, `ports/` (from `test/spec/1[5-8]-port-*.provable`).

`textbook/tm-fuel.provable` is not in the corpus: its step-count lemma
`pluses-small-step` proves (since ADR 0006, 3.7), but `tm-small-big-eq`
proves only with that lemma as `:rule-classes (:rewrite :linear)`, so the
file as written does not prove. `textbook/plus.provable` (a recursive `plus` on the built-in `Nat`) is
not either: `plus-comm` and `plus-assoc` stay open even with their lemmas.

**The measures** (`run.mjs`), per case:

| Column | Meaning |
| --- | --- |
| `hit` | a suggested lemma is the deleted one, up to names and the order of an equation's sides: `top` (first), `any`, `instance` (a narrower one), `no` |
| `top` | accepting the first suggestion makes the theorem prove |
| `file` | accepting the first suggestion of the first open theorem, for up to 3 rounds, makes the file prove with mm0-c's verdict: the round, or `no` |

```sh
node test/bench/suggest/run.mjs --mode fast        # a normal check's suggestions, as printed
node test/bench/suggest/run.mjs --mode full        # provable check --suggest full, ranked by what was checked
node test/bench/suggest/run.mjs --mode advise      # provable advise's edit
node test/bench/suggest/run.mjs --provable OLD        # another binary's suggestions, as printed
test/bench/suggest/run-all.sh [OLD]                # every mode: results-*.tsv
node test/bench/suggest/run.mjs --gate             # the gate's subset (gate.txt), full mode, against ../baseline/suggest.tsv
```

**The gate** runs the cases of `gate.txt` in full mode (about a minute), against
`../baseline/suggest.tsv`, a ratchet: a case whose `top` or `file` was a
success there may not stop being one. The whole corpus takes longer; run
`run-all.sh` for it.

**Results** (`results-*.tsv`, 40 cases). "Before" is the binary of
`waterfall` at e6045b83, before the display fix and the pipeline; "11-29" the
pipeline (as of 2026-11-29); "now" (2026-11-30) adds the lemmas about terms
the checkpoint does not show (docs/language.md, Suggestions, step 2: the
side condition, the shapes of two defs, a constant freed). The "now" runs
ran side by side, so their times are longer than alone; alone, a
normal check of a failed theorem takes about 5% longer than at 11-29, and a
full one the same.

| | lemma suggested (first) | top proves the theorem | file proves in 3 rounds | time |
| --- | --- | --- | --- | --- |
| before, `provable check` | 6 (6) | 8 | 10 | 668 s |
| before, `provable advise` | 3 (3) | 9 | 10 | 541 s |
| 11-29, `provable check` | 18 (18) | 19 | 23 | 614 s |
| 11-29, `provable check --suggest full` | 18 (18) | 20 | 25 | 845 s |
| 11-29, `provable advise` | 18 (18) | 22 | 22 | 565 s |
| now, `provable check` | 24 (16) | 20 | 23 | 971 s |
| now, `provable check --suggest full` | 27 (24) | 35 | 37 | 371 s |
| now, `provable advise` | 24 (24) | 37 | 36 | 722 s |

A normal check prints the new lemmas after the others, so its first
suggestion seldom changes; the full check and the advisor try them (with
steps of their own) and rank them by what they did. Still open in full
mode: `tm--tm-small-big-eq--step-shrinks` (what fails is a def's measure
obligation, E030, which gets no suggestions), `types--keys-bal--app-assoc` (`append-assoc` is suggested and
proves, but the theorem needs more steps than a trial gives), and the
port of `decode-encode`, whose first suggestion proves the theorem but not
the file. `top` still fails for `filter-append`, `le-flip` and
`count-insert`, whose files prove in 2 or 3 rounds.
