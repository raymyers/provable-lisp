# Rust cold-start trial, 2026-11-27

**Question:** with the Rust implementation and the design-B guide, can fresh agents prove the three trial specs?

**Setup:**
- Three fresh agents, one per spec. Each had only the main guide (`cannon-lisp-core.md`, design B since 2026-11-27), the spec's `SPEC.canon` and the Rust `canon` binary (commit e80c4da5), in a folder outside the repository.
- They were told not to read the source, the tests, the examples or other trials.
- Each kept a log (`LOG.md`); the folders here hold the spec, the agent's code and proof, and the log.

| Spec | Result | Checks | Design B trial (JS, 11-25) |
| --- | --- | --- | --- |
| `bst` | SPEC-PROVEN, kernel verdict | 2 | 2 |
| `rle` | SPEC-PROVEN, kernel verdict | 3 | 3 |
| `merge` | SPEC-PROVEN, kernel verdict | 4 | 4 |

Every result was rechecked outside the agents' runs, and the specs are unchanged. `canon audit` found nothing for `bst` and `rle`; for `merge` it reports the survivor `(flip <= <)`, which differs only on unordered input, where the spec says nothing about the order of equal elements.

## What the agents did

- **bst:** four lemmas (`all-lt-insert`, `all-gt-insert`, `all-lt-not-in`, `all-gt-not-in`), each `(induct t)`; the spec properties cite their instances in the node case. Proven on the first check: the guide's Rules section uses this very example.
- **rle:** `repeat-succ`, `decode-push` and `runs-ok-push`; each spec property is `(use lemma) (induct)`. The one stuck report's `:suggest ((cases tail))` was the missing step.
- **merge:** a helper `le-hd` (`a` is at most the head), `ordered-cons` as an equation and `le-hd-merge`; `merge-ordered` cites instances in each `:if` case of a nested `(cases ys)`.

## Findings

1. [x] **A stuck report's hypothesis kept the case's variable** (rle): `:hyps` showed `(runs-ok rs)`, not `rs` as the case's pattern, though the guide says the hypotheses use the `:where` names. *Fixed: hypotheses, goal and near-miss conditions are written at the `:where` patterns, `(runs-ok (cons (run count item) tail))`.*
2. [x] **No near-miss for a cited rule that did not fire** (merge, check 2): with `le-hd-merge` cited as a bare rule, the goal became `false` with `(< (car (merge s ys)) a)`, `le-hd` having opened, and `:near-misses` was empty. The report also used `car` there. *Fixed: when the term a near-miss matched is gone from the case (here `le-hd` opened after the rule failed), the proof's near-misses are listed, `(le-hd-merge (and (le-hd a s) (le-hd a (cons head tail))))`, with `(cases (le-hd a s))` suggested. `(consp (merge ..))` now prints as `(not (= (merge ..) nil))`. Still open: `car` of a call's result has no Canon name.*
3. [x] **A hypothesis about a split variable stayed folded** (merge, check 2): `(ordered xs)` with `:where ((xs (cons a s)))` was not unfolded, and `:blocked` said it waited on `xs` "because (variable xs)". *As specified: `ordered`'s nested pattern would test `s`, so Canon's rule does not open it. The report now shows `(ordered (cons a s))` waiting on `s`.*
4. [ ] **`:suggest` offered no lemma** for merge's `(ordered (cons a (merge s ys)))`, only `(cases s)`.
5. [x] **Guide gaps:** what a clean `audit` prints (`(audit SPEC.canon)` alone); that a case's pattern names may be used in instances it cites; that a nested pattern works under `cases` as under `induct`. *Fixed in the guide.*
