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

- [x] **They show the wrong case.**
  - `bst` saw one goal, `(member x l)`, for about 15 checks, with the IH's hypotheses present. The real failure was another subcase, where a lemma wasn't firing.
  - Several reports show the goal from before the case split next to that case's hypotheses.

  *Fixed. The report listed every unproved leaf of the first simplification, including leaves the IH closes in a later stage; each leaf is now tried on its own and only failing ones are shown. `?` shows the case as `:where` patterns and its guards. Cases: `stuck-report-shows-failing-case`, `question-mark-shows-case`.*
- [x] **Output is in the internal encoding:**
  - `(car (cdr (car rs)))` instead of field names;
  - `(cons run (cons ... nil))` for a constructor;
  - `(consp t)`, and `(not (< x 0))` as a `Nat` fact;
  - `v-xs` and `c-dp` in `?` output and in errors.

  The guide's "copy a stuck term straight into a lemma" is false until this is fixed.

  *Fixed. A value taken apart is shown once as a pattern, `:where ((rs (cons (run count item) tail)))`, and the hypotheses and goal use the field names. Constructors print as constructors, the constructor tests and `Nat` facts this implies are dropped, and prover messages use Canon names. `(induct (f ...))` on a non-recursive `f` is now E020 with advice. Cases: `stuck-report-names-fields-of-elements`, `stuck-report-prints-constructors`, `induct-on-non-recursive-def`.*
- [x] **`:suggest` was usually wrong or empty,** often `(cases X)` for a split already done. `:near-misses` was the useful field.

  *Fixed in part. No `(cases X)` on a value already split; no IH-shaped lemma when the proof doesn't induct; and for a call blocked on an `if`-def, the one-step equation, which here is the agent's `repeat-succ`. Case: `stuck-report-suggests-unfolding-lemma`.*
- [x] **A near-miss and a suggestion showed garbage:** `(in-member (and (and true (not (< x 0))) true))`.

  *Fixed. The near-miss kept the first failed attempt, made where the type facts were not in scope. It now keeps the attempt that got furthest, so it says `(in-member (and (bst t) (in x t)))`, and `true` and `Nat` facts are tidied out.*
- [x] **Some reports list the hypothesis `(not true)`** and still don't close. *Not seen since the element-types fix in group 4, which it came from; near-misses now keep their `Nat` conditions so a missing type fact is visible.*

### 3. Rules from lemmas

- [x] **Bare-name rules don't fire** when a variable appears only in the hypotheses, or when the conclusion is `(not P)`. The example is `(implies (and (all-lt t b) (>= x b)) (not (in x t)))`. Both agents ended up citing instances. Either make these fire (a free variable bound by matching a hypothesis; `(not P)` rewriting `P` to `false`) or say in the guide how they behave.

  *Fixed, both ways round: a rule with such a variable was skipped outright, and now binds it from a fact; `(not P)` now rewrites `P` to `false`. bst's original `(defproof member-correct (use all-lt-not-in all-gt-not-in) (induct))` proves. Case: `rule-binds-hypothesis-only-variable`.*
- [x] **A rule whose left side mentions a non-recursive def never fires,** because the def unfolds first. Say so in the guide, or match rules before unfolding.

  *Fixed: such a rule is tried before the call's arguments are rewritten. Case: `rule-about-non-recursive-def`.*
- [x] **Bare-name citations vs instances.** `member-correct` with `(use in-member member-in)` was stuck, while instances worked.
  - *Found while fixing group 2:* a rule fires on a hypothesis only when its conditions come earlier among the hypotheses. With `member-in`, `(implies (and (member x t) (not (in x t))) false)` proves and `(implies (and (not (in x t)) (member x t)) false)` doesn't.

  *Fixed: when a case is otherwise stuck, each hypothesis that a rule could rewrite is rewritten without itself, with the goal's negation assumed, as ACL2 rewrites a clause's literals; a contradiction closes the case. With the free-variable fix, `(use in-member member-in)` with `(cases (in x t))` also proves `member-correct`. Case: `rule-fires-on-earlier-hypothesis`.*

### 4. Types and values

- [x] **Fields of list elements aren't known to have their types.** In `(List Run)`, a run's count is not known to be a `Nat`, so a rule with a `Nat` condition never fires. This blocked a whole design.

  *Fixed. The type recognizers obeyed Canon's unfolding rule, so `(p-list-run rs)` never opened. They are internal and now open freely. With two more fixes, the agent's first design proves with one-line proofs: a test on a def's own recursive result no longer stops it opening (`encode` over `push`), and a rule like `decode-push` is tried before `push` opens. Cases: `field-of-list-element-has-its-type`, `run-length-encoding-proves`.*
- [x] **`nil` vs `false`:** a def with `(if (= xs nil) ...)` gave the hypothesis `(not (= xs false))`, and the induction failed. The same def written with `match` worked.

  *The display is fixed: a def's parameter overwrote the property's in the decoder's name table without its type, so `nil` printed as `false`. The failing induction did not reproduce in variants of the trial's def; it was probably the element-type bug.*
- [x] **Linear arithmetic:** over `Nat`, `(not (< x v))` and `(not (< v x))` do not give `(= x v)`.

  *Fixed. The split into `<`, `>` and `=` existed, but `v` was not known to be an integer: a fact `(and (not a) b)` was never taken apart. Case: `nat-equal-from-both-bounds`.*

### 5. Audit

- [x] **A survivor was reported on an input that violates the property's hypothesis** (a tree that is not a search tree). Testing rarely satisfies hypotheses like `bst`. *Fixed: a survivor's difference must be on an input some property's hypothesis allows. Case: `audit-survivor-only-where-spec-is-silent`. Testing that rarely satisfies a hypothesis is still a weakness of the generator.*
- [x] **It mutates helpers that exist only in `PROOF.canon`.** *Fixed: a file with a `defproof` is not code. Case: `audit-skips-proof-files`.*
- [x] **It once failed with `fits is already defined` (E011)** and worked on rerun. *Not reproduced. `fits` was a `PROOF.canon` helper, and proof files are no longer loaded as code, so this most likely went with the previous item.*
- [x] **The guide doesn't say how `canon audit SPEC.canon` finds the code.** *Fixed in Checking the Spec.*

### 6. Smaller

- [x] **No `explain` pages for E031, E033 and W001.** *Fixed.*
- [x] **W001 said a hint was unused** while the gate listed it under `:uses`. *Fixed: `hint-used-in-have-is-not-unused`.*
- [x] **`ask (plan ...)` shows the wrong induction hypothesis** for defs with nested matches or measures. *Fixed: the IHs come from the def's actual recursive calls, nested matches are cases with `:where`, `_` gets a name, and an `if`-def has a plan. Cases: `ask-plan-follows-real-calls`, `ask-plan-if-def`.*
- [x] **`(induct (f ...))` on a `:measure n` def** that matches on `xs` gave E022, "not a strict subterm". *Fixed in part: `ih` may be cited where the measure is smaller, and the induction scheme uses the def's measure (and crashed before when it could not be admitted). The scheme's base case can still need a split that plain `(induct (f ...))` does without. Case: `ih-at-measure-smaller-arguments`.*
- [x] **E022 inside an induction case** says "(ih ...) is only available inside (induct ...)", for `(have X (use (ih x l)))`. Either the guide or the error is wrong. *The error was wrong: a `have` is proved on its own, so `ih` can't be used there, and the message now says that. Case: `ih-in-have-explains`.*
- [x] **Guide gaps:** *Fixed: "Cases in detail" under Proofs.*
  - how to name variables for nested matches in a `case`;
  - how to write `:if` guards for nested ifs;
  - that non-recursive defs unfold eagerly.

## Rerun

After the fixes, rerun both specs with fresh agents and the same prompt, and add a third spec. Compare the number of checks, the workarounds, and the bugs hit.

## Rerun results (after groups 1–6)

Fresh agents, same prompt, same tool frozen at the fixes above. Files are in `rerun/`.

| Spec | Before | After |
| --- | --- | --- |
| `bst` | 23 checks, ~8 min | SPEC-PROVEN, verdict too. 3 checks. Plain `(use ...) (induct)` proofs with bare-name rules. |
| `rle` | ~75 checks, 4 designs | SPEC-PROVEN, verdict too. 5 checks, first (natural) design, one-line proofs. |
| `merge` (new) | | Stopped after 22 checks and ~50 min. `merge-occ` proved; `merge-ordered` never did. |

### New findings

- **Lexicographic defs are the weak spot.** `merge` recurses on either list, so it is admitted by a lexicographic measure:
  - `ih` under `(induct (merge xs ys))` gave E022 "not a strict subterm", although `merge`'s order allows it. The measure fix in group 6 covers only `:measure` defs, not lexicographic ones.
  - `(use (lemma ...))` instances in its cases gave an internal error, `:use: bad substitution ((car p$t-merge-ordered) ...)`. Bare rule names in the main case goal gave the same error.
  - With an explicit `:measure (+ (len xs) (len ys))`, every `(induct (merge xs ys))` failed with "bad induction hint", and `merge-occ` regressed.
  - Two checks ran past 5 minutes with no output.
  - A fuel-style lemma failed with "induction ... did not finish the proof. 0 checkpoints", with no goal shown.
  - Each check took about 50 s.
  - Stuck reports showed internal names (`v_p_dollar_t_merge_ordered`, `car`/`cdr`/`consp`) of the packed pair.
- **`ask (plan ...)` captures a variable:** a property parameter `a` and `merge`'s pattern variable `a` print the same, giving `(ordered (cons a (cons a s)))`.
- **`have` does not see the property's own hypotheses** (`(ordered xs)` was missing inside a `have`), while the guide says a `have` is proved "under the current case's hypotheses".
- **A non-recursive def opened over a call's result** (rle: `push` on `(encode t)`) still prints as `car`/`cdr`/`consp` of `(encode t)`. `:where` only names parts of variables, and the guide's "any term in them is valid Canon" is false there. No candidate lemma is offered, since `push` is gone.
- **`:simp` scope:** `:simp` lemmas in `PROOF.canon` do not apply to proofs of `SPEC.canon` properties. The guide's "every proof in its own file" misled the bst agent, and the stuck report gives no hint that an out-of-scope rule matches.
- **`:suggest` offered `(cases l)` where a generalized lemma was needed**, both in bst (`(all-lt (insert x l) v)`) and in rle.
- **A clean audit prints only `(audit SPEC.canon)`.** Two agents could not tell whether the checks ran.

### Fixed after the rerun

- **Exponential unfolding.** To decide whether a recursive call may open, `auto` simplified the whole opened body, which tried to open the calls inside it, and only then applied Canon's unfolding rule. With two recursive calls (`merge`), that is exponential, and it was the hang. The constructor tests that guard recursive calls are now checked first, cheaply. `merge-occ` went from 41 s to 0.6 s; the transcripts from about 59 s to 42 s.
- **Pair scheme** (for orders over several arguments):
  - stuck reports name its projections `xs`, `ys`;
  - `(:instance ...)` hints and `have`s inside it no longer give "bad substitution";
  - a `:measure` over several parameters uses it too (it was "bad induction hint");
  - its body is the def as written, not with parameters fixed, so its induction hypotheses match;
  - `ih` there is a clear E022.
- **Types of parts from a type fact:** a recognizer fact such as `(p-list-nat ys)` is unfolded, so `(consp ys)` gives the type of `(cdr ys)`.
- **Rules:**
  - A condition that simplifies to a fact of the context is relieved.
  - A non-recursive Bool def counts as Boolean, so a rule concluding `(first-ge a s)` fires.
  - Conditions are relieved through three rules in a chain, not two (no measurable cost).
  - Free variables are no longer bound from type hypotheses.
  - A `(cons a s)` pattern matches a term known to be a cons.
- **Result:** the merge spec proves, kernel verified, with or without a `:measure`, from four short lemmas and one-line proofs. Cases: `merge-proves`, `merge-with-measure-proves`, `ih-under-order-on-several-arguments`.
