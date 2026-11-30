# The suggestion benchmark

Failing theorems with a known missing lemma, to measure `:suggest` and
`canon advise` (cannon-lisp-core.md, Feedback: Suggestions; Advice).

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
- `web/examples/rle.canon` (`decode-encode` without `decode-push`), `sort.canon`, `merge.canon`;
- the IsaPlanner lemma files `isaplanner/lemmas/A.canon` and `B.canon` (the
  agent trials' lemmas, `isaplanner/agents/`, as defthms);
- the store benchmark `store/types.canon`;
- two spec ports, `ports/` (from `test/spec/1[5-8]-port-*.canon`).

`textbook/tm-fuel.canon` is not in the corpus: its step-count lemma
`pluses-small-step` proves (since ADR 0006, 3.7), but `tm-small-big-eq`
proves only with that lemma as `:rule-classes (:rewrite :linear)`, so the
file as written does not prove. `textbook/plus.canon` (a recursive `plus` on the built-in `Nat`) is
not either: `plus-comm` and `plus-assoc` stay open even with their lemmas.

**The measures** (`run.mjs`), per case:

| Column | Meaning |
| --- | --- |
| `hit` | a suggested lemma is the deleted one, up to names and the order of an equation's sides: `top` (first), `any`, `instance` (a narrower one), `no` |
| `top` | accepting the first suggestion makes the theorem prove |
| `file` | accepting the first suggestion of the first open theorem, for up to 3 rounds, makes the file prove with mm0-c's verdict: the round, or `no` |

```sh
node bench/suggest/run.mjs --mode fast        # a normal check's suggestions, as printed
node bench/suggest/run.mjs --mode full        # canon check --suggest full, ranked by what was checked
node bench/suggest/run.mjs --mode advise      # canon advise's edit
node bench/suggest/run.mjs --canon OLD        # another binary's suggestions, as printed
bench/suggest/run-all.sh [OLD]                # every mode: results-*.tsv
node bench/suggest/run.mjs --gate             # the gate's subset (gate.txt), full mode, against ../baseline/suggest.tsv
```

**The gate** runs the cases of `gate.txt` in full mode (about a minute), against
`../baseline/suggest.tsv`, a ratchet: a case whose `top` or `file` was a
success there may not stop being one. The whole corpus takes longer; run
`run-all.sh` for it.

**Results** (`results-*.tsv`, 2026-11-29, 40 cases). "Before" is the
binary of `waterfall` at e6045b83, before the display fix and the pipeline.

| | lemma suggested (first) | top proves the theorem | file proves in 3 rounds | time |
| --- | --- | --- | --- | --- |
| before, `canon check` | 6 (6) | 8 | 10 | 668 s |
| before, `canon advise` | 3 (3) | 9 | 10 | 541 s |
| now, `canon check` | 18 (18) | 19 | 23 | 614 s |
| now, `canon check --suggest full` | 18 (18) | 20 | 25 | 845 s |
| now, `canon advise` | 18 (18) | 22 | 22 | 565 s |

Most of what is left open is about `take`, `drop` and `len` (IsaPlanner A's
`rev-drop`, `rev-take`, `p72`, `p74`): the lemma they need is about a term
that the stuck checkpoint does not show.
