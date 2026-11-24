# Cold-start trial, 2026-11-24

**Question:** can an agent that has read only `cannon-lisp-core.md` write code that meets a spec, and prove it?

**Setup:**
- Two fresh agents each got the guide, a `SPEC.canon` they had never seen, and the `canon` command.
- They were not allowed to read the source, the tests, the examples or the README.
- Each kept a log (`LOG.md`) and wrote a report.
- Each folder here holds the spec, the agent's code and proof, and the log.

| Trial | Spec | Result | Effort |
| --- | --- | --- | --- |
| `bst/` | insert, member, the search-tree invariant | SPEC-PROVEN, verdict too; 6 lemmas | 23 checks, ~8 min. About 20 checks went on `member-correct`. |
| `rle/` | `decode` inverts `encode`; runs well-formed | SPEC-PROVEN, verdict too; 8 lemmas | About 75 checks, ~24 min. 4 code designs, 3 dropped because of tool bugs. |

**Verdict:** the guide is enough to get started, and the core works. Learnability is limited by:
1. crashes on ordinary code;
2. stuck reports that point at the wrong place;
3. output in the internal encoding rather than Canon.

## Found before the agents started

The checker rejected three ordinary defs in the human's spec on termination. These are fixed, and `test/spec/03-termination.canon` has a case for each fix.

- **`repeat` counting a `Nat` down** with `(- n 1)` under `(= n 0)` needed a `:measure`. Now each `Nat` parameter is tried as the measure.
- **`runs-ok` recursing on `(cons (run m y) t)`** inside the case `(cons (run n x) (cons (run m y) t))` was not structural. A constructor call that rebuilds a matched value from its own fields is now that value.
- **`decode`** failed only because it calls `repeat`.

## Findings, in fix order

Status: `[ ]` open, `[x]` fixed (with the case that tests it).

### 1. Crashes and silent acceptance

- [x] **Crash admitting a def** whose recursive call sits inside a `cons` and changes another argument: `(defun enc ((xs (List Nat)) (c Nat)) (List Nat) (match xs (nil nil) ((cons h t) (cons c (enc t h)))))`. The error is `TypeError ... reading 'length'` in `Session.isConst`, reached from `resimpIHs`. The same crash happens when citing `ih` with a call term as an argument, such as `(ih k (hd xs) ...)`. *Fixed: `recursive-call-in-cons-with-changed-argument`.*
- [x] **A `defproof` for a name that does not exist** is accepted. Alone in a file it gives SPEC-PROVEN. *Fixed: E023, `proof-of-unknown-name-is-open`.*
- [ ] **Names in a `(case pattern ...)` that never bind** are accepted silently. *Not reproduced: the trial's names do bind. The trial's symptom (`?` showing `rs`, not `r`/`t`) is the stuck-report problem in group 2.*
- [x] **Measure obligations can't be proved.** `(defproof encode.measure.1 ...)` is ignored, and `ask (plan encode.measure.1)` says "unknown property". The guide says this is how to prove one. *Fixed. `(defproof f.measure.k (use lemma ...))` now works, and the obligation sees the parameters' types (datatype parameters are fixed in measured defs, as `Nat` ones were). Inequality lemmas are now linear facts. Cases: `measure-obligation-proven-with-lemma`, `inequality-lemma-is-linear-fact`.*

### 2. Stuck reports

- [ ] **They show the wrong case.**
  - `bst` saw one goal, `(member x l)`, for about 15 checks, with the IH's hypotheses present. The real failure was another subcase, where a lemma wasn't firing.
  - Several reports show the goal from before the case split next to that case's hypotheses.
- [ ] **Output is in the internal encoding:**
  - `(car (cdr (car rs)))` instead of field names;
  - `(cons run (cons ... nil))` for a constructor;
  - `(consp t)`, and `(not (< x 0))` as a `Nat` fact;
  - `v-xs` and `c-dp` in `?` output and in errors.

  The guide's "copy a stuck term straight into a lemma" is false until this is fixed.
- [ ] **`:suggest` was usually wrong or empty,** often `(cases X)` for a split already done. `:near-misses` was the useful field.
- [ ] **A near-miss and a suggestion showed garbage:** `(in-member (and (and true (not (< x 0))) true))`.
- [ ] **Some reports list the hypothesis `(not true)`** and still don't close.

### 3. Rules from lemmas

- [ ] **Bare-name rules don't fire** when a variable appears only in the hypotheses, or when the conclusion is `(not P)`. The example is `(implies (and (all-lt t b) (>= x b)) (not (in x t)))`. Both agents ended up citing instances. Either make these fire (a free variable bound by matching a hypothesis; `(not P)` rewriting `P` to `false`) or say in the guide how they behave.
- [ ] **A rule whose left side mentions a non-recursive def never fires,** because the def unfolds first. Say so in the guide, or match rules before unfolding.
- [ ] **Bare-name citations vs instances.** `member-correct` with `(use in-member member-in)` was stuck, while instances worked.

### 4. Types and values

- [ ] **Fields of list elements aren't known to have their types.** In `(List Run)`, a run's count is not known to be a `Nat`, so a rule with a `Nat` condition never fires. This blocked a whole design.
- [ ] **`nil` vs `false`:** a def with `(if (= xs nil) ...)` gave the hypothesis `(not (= xs false))`, and the induction failed. The same def written with `match` worked.
- [ ] **Linear arithmetic:** over `Nat`, `(not (< x v))` and `(not (< v x))` do not give `(= x v)`.

### 5. Audit

- [ ] **A survivor was reported on an input that violates the property's hypothesis** (a tree that is not a search tree). Testing rarely satisfies hypotheses like `bst`.
- [ ] **It mutates helpers that exist only in `PROOF.canon`.**
- [ ] **It once failed with `fits is already defined` (E011)** and worked on rerun.
- [ ] **The guide doesn't say how `canon audit SPEC.canon` finds the code.**

### 6. Smaller

- [x] **No `explain` pages for E031, E033 and W001.** *Fixed.*
- [x] **W001 said a hint was unused** while the gate listed it under `:uses`. *Fixed: `hint-used-in-have-is-not-unused`.*
- [ ] **`ask (plan ...)` shows the wrong induction hypothesis** for defs with nested matches or measures.
- [ ] **`(induct (f ...))` on a `:measure n` def** that matches on `xs` gave E022, "not a strict subterm".
- [ ] **E022 inside an induction case** says "(ih ...) is only available inside (induct ...)", for `(have X (use (ih x l)))`. Either the guide or the error is wrong.
- [ ] **Guide gaps:**
  - how to name variables for nested matches in a `case`;
  - how to write `:if` guards for nested ifs;
  - that non-recursive defs unfold eagerly.

## Rerun

After the fixes, rerun both specs with fresh agents and the same prompt, and add a third spec. Compare the number of checks, the workarounds, and the bugs hit.
