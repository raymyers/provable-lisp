# Design B trial, 2026-11-25

**Question:** with `auto` reduced to design B (ADR 0002), can cold-start agents still prove the three specs, and at what cost?

**Setup:**
- Fresh agents, with the same prompt as the 2026-11-24 trials.
- The guide is `provable-lisp-core.md` in this folder (`cannon-lisp-core.md` when the trial ran): the main guide with `auto`, Rules and `:simp` rewritten to design B. It became the main guide on 2026-11-27, with three clarifications: an instance cited inside a `(case ...)` belongs to that case, the near-miss split suggestion, and `:looped` described without the JS's rewrite count.
- The tool is the JS implementation with `CANON_B=1`. It differs from the default as follows:
  - only cited rules apply; there is no `:simp`;
  - a rule's conditions close without other rules, though the generated type lemmas still apply;
  - no free-variable search;
  - no rewriting of hypotheses against each other.
- The spec suite under `CANON_B=1` passes 153 of 161. The 8 failures test exactly what B removes, including the merge example, which relied on three levels of rule chaining.

| Spec | First trial (11-24) | Rerun, current design | Design B |
| --- | --- | --- | --- |
| `bst` | 23 checks | 3 checks | **2 checks** |
| `rle` | about 75 checks, 4 designs | 5 checks | **3 checks** |
| `merge` | (new spec in the rerun) | stopped after 22 checks (before the fixes for orders over several arguments) | **4 checks** |

All three reached SPEC-PROVEN, with the kernel's verdict too.

## What the agents did

- **bst:** four lemmas. `member-correct` cites the instances `(all-gt-not-in x r v)` and `(all-lt-not-in x l v)` in the node case. The guide's rule "every variable of a rule must occur in its left side", with this very example, led there directly.
- **rle:**
  - `repeat-succ`, `decode-push` and `runs-ok-push`;
  - each spec property is `(use lemma) (induct)`.
- **merge:**
  - a helper `lb` ("`a` is at most the head of `l`");
  - `lb-merge` and `ordered-cons`;
  - for `merge-ordered`, citing instances of `ordered-cons` about the hypotheses, prompted by the guide's "rules rewrite the goal, not the hypotheses".

## Findings

- **`:suggest` gave no lemma in any of the three.** It offered only `(cases ...)`, sometimes on a value already split (merge). The agents found the lemmas from the guide.
- **`car`/`cdr`/`consp` in stuck reports** (rle, merge):
  - when a non-recursive def opens on an unknown call result (`push` on `(encode t)`);
  - under the pair induction for merge, where `:where` is missing.

  The guide's "any term in them is valid Canon" is false there. (Found in the rerun too.)
- **The induction hypothesis is not shown** in stuck reports.
- **The E022 note for orders over several arguments** says what is not allowed, but not how to state lemmas instead.
- **An instance whose conditions do not close** silently does not appear among the hypotheses.
- **A clean audit prints only `(audit SPEC.canon)`** (all three).
- **merge's audit survivor is real:** `(flip <= <)` differs only on unordered inputs, and `merge-occ` has no hypothesis, so the spec does not pin down merge there.

## Verdict

Design B did not cost checks on these specs. It cost fewer, because the guide could state exactly when a rule fires, and the agents followed that. These three specs do not settle the open question of one level of rule chaining; nothing here needed it.
