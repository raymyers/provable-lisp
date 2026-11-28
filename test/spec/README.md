# Canon feature tests

One case per feature of `../../cannon-lisp-core.md`, grouped by the guide's
sections. Every case starts as `todo`. When a feature is implemented and its
case passes, the runner reports it as `NEW` and fails until the `todo`
line is deleted, so a passing feature is ticked off on purpose and cannot
quietly break again.

```
node test/spec.mjs                    # all cases
node test/spec.mjs --list             # the checklist: [x] passing, [ ] not yet
node test/spec.mjs --grep measure     # cases whose name or feature matches
node test/spec.mjs --verbose test/spec/03-termination.canon
CANON=./target/canon node test/spec.mjs   # run another implementation
```

Cases run the `canon` command as a separate process in a fresh temporary
directory, so they don't depend on the implementation language. `CANON`
defaults to `node src/canon.js`.

## Case format

```lisp
;;;; case measure-obligation-open        ; starts a case; the name is unique in the file
;; feature: measure                       ; a short tag, used by --list and --grep
;; todo                                   ; not implemented yet (optionally `todo: reason`)
;; Free comment lines are allowed here.
;; $ canon check main.canon               ; the command, run with sh in the case's directory
                                          ; (VAR=value assignments may come before canon)
;; expect: (open range.measure.1 :code E030 ...)
;; expect-not: (proven range.measure.1 ...)
(defun range ...)                         ; the case's files (main.canon unless named)
;;; file SPEC.canon                       ; starts a named file
...
```

The checks are:

| Directive | Passes when |
| --- | --- |
| `expect: PATTERN` | some form in stdout, at any depth, matches PATTERN |
| `expect-not: PATTERN` | no form in stdout matches PATTERN |
| `output: TEXT` | stdout, trimmed, is exactly TEXT |
| `contains: TEXT` | stdout contains TEXT |
| `creates: FILE` | the command wrote FILE |

In a pattern, `_` matches any one form and `...` matches any run of forms.
Everything else must be equal, and case matters. A pattern may continue
over several `;;` lines until its parentheses balance. Each case needs at
least one check other than `expect-not`.

## Output conventions the cases assume

The guide fixes the shapes of `gate`, `stuck`, `survivor`, `lemma`,
counterexamples, the codes E021, E030 and A003, and lists printed as
`(list ...)`. The cases also assume the following, which the guide does not
fix. Change them here and in the cases if the implementation settles
differently:

- Errors print as `(error NAME :code Ennn ...)`, where NAME is the
  definition or property at fault. A cycle of citations is printed as a list
  of the names, such as `(p q p)`.
- Warnings print as `(warning NAME :code Wnnn ...)`. They name the
  property and the unused hint.
- `canon ask '(eval e)'` prints just the value. `(test p)` prints
  `(pass p ...)` or a counterexample in the form `((x v) ...)`. `(plan p)`
  includes `(induct ...)` and a `(case pattern ...)` per case.
- `(simp e)` prints `(simp NORMAL-FORM :rules (names...))`, `(plan p)`
  prints `(plan p (induct call) (case pattern [:ih (...)] :goal g) ...)`,
  and `(rules f)` prints `(rules f (defun f) (defprop name [:simp]) ...)`.
- A stuck goal inside a proof prints `(goal NAME :hyps (...) :goal g)` for `?`.
- A failed `defthm` prints its key checkpoints, each as `(checkpoint NAME
  :goal-name "Subgoal *1/2'" [:where (...)] [:hyps (...)] :goal g :blocked
  (...) :near-misses (...) :counterexample c :suggest (...))`, where a
  `defprop`'s proof prints `(stuck NAME :code E021 ...)` with the same fields.
- `canon audit` prints `(audit FILE ...)`, containing `(survivor ...)`,
  `(vacuous NAME ...)`, `(independent NAME ...)`, `(uncovered NAME ...)` and
  `(unverified-io NAME ...)`. Audit finds the code in the same directory as
  the spec.
- `--verdict` prints a second `(verdict FILE ... SPEC-PROVEN|SPEC-OPEN)`
  from the kernel, which is mm0-c here. The format of `-o PROOF.cert` is
  not tested, only that the file is written.
- A Base with `len`, `all`, `Maybe`, `Order` (with `le`, `total`, `trans`)
  and `NatOrder`. Other list functions are defined in each case, so the
  cases don't depend on Base's names.

## Not covered yet

- Slow-proof warnings (over 1 second) and the 10,000-rewrite limit's exact
  count.
- That each template argument compiles to its own first-order function, and
  that the kernel sees types as hypotheses. Neither is visible in the output.
- Audit's lawful models for interface parameters, and the unused-`do`-value
  warning (the `do` syntax is in the `io` subguide, which isn't written).
- The subguides' features (`io`, `arrays`, `par`, `ints`) beyond `canon guide`
  printing them.
