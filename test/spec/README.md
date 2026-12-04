# Provable Lisp feature tests

One case per feature of `../../docs/language.md`, grouped by the guide's
sections. Every case starts as `todo`. When a feature is implemented and its
case passes, the runner reports it as `NEW` and fails until the `todo`
line is deleted, so a passing feature is ticked off on purpose and cannot
quietly break again.

```
node test/spec.mjs                    # all cases
node test/spec.mjs --list             # the checklist: [x] passing, [ ] not yet
node test/spec.mjs --grep measure     # cases whose name or feature matches
node test/spec.mjs --verbose test/spec/03-termination.provable
PROVABLE=./target/provable node test/spec.mjs   # run another implementation
```

Cases run the `provable` command as a separate process in a fresh temporary
directory, so they don't depend on the implementation language. `PROVABLE`
defaults to the Rust build, `src/provable/target/release/provable`.

## Case format

```lisp
;;;; case measure-obligation-open        ; starts a case; the name is unique in the file
;; feature: measure                       ; a short tag, used by --list and --grep
;; todo                                   ; not implemented yet (optionally `todo: reason`)
;; Free comment lines are allowed here.
;; $ provable check main.provable               ; the command, run with sh in the case's directory
                                          ; (VAR=value assignments may come before provable)
;; expect: (open range.measure.1 :code E030 ...)
;; expect-not: (proven range.measure.1 ...)
(defun range ...)                         ; the case's files (main.provable unless named)
;;; file lib.provable                        ; starts a named file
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

The guide fixes the shapes of `gate`, `checkpoint`, `survivor`, `lemma`,
counterexamples, the codes E021, E030 and A003, and lists printed as
`(list ...)`. The cases also assume the following, which the guide does not
fix. Change them here and in the cases if the implementation settles
differently:

- Errors print as `(error NAME :code Ennn ...)`, where NAME is the
  definition or theorem at fault, ending `:at (LINE COL)` (or `:at ("FILE"
  LINE COL)` in an imported file) where the source position is known. A cycle of `:use` citations is printed as
  a list of the names, such as `(p q p)`.
- Warnings print as `(warning NAME :code Wnnn ...)`. They name the
  theorem.
- `provable ask '(eval e)'` prints just the value. `(test p)` prints
  `(pass p ...)` or a counterexample in the form `((x v) ...)`.
- `(simp e)` prints `(simp NORMAL-FORM :rules (names...))`, and `(rules f)`
  prints `(rules f (defun f) (defthm name) ...)`.
- A failed `defthm` prints its key checkpoints, each as `(checkpoint NAME
  :goal-name "Subgoal *1/2'" [:where (...)] [:hyps (...)] :goal g :blocked
  (...) :near-misses (...) :counterexample c :suggest (...))`; one with
  no checkpoint recorded prints `(stuck NAME :code E021 ...)` with the same
  fields.
- `provable audit` prints `(audit FILE ...)`, containing `(survivor ...)`,
  `(vacuous NAME ...)`, `(independent NAME ...)`, `(uncovered NAME ...)` and
  `(unverified-io NAME ...)`. It looks at FILE and what it imports, not at
  the files that import it.
- `provable check FILE` ends `(gate FILE ITEM... PROVEN|OPEN)`; with `--only`,
  `ITEMS-PROVEN|ITEMS-OPEN` instead, never the file's verdict. There are no
  spec, code or proof files (M8): a file is checked after what it imports.
- `--verdict` prints a second `(verdict FILE ... PROVEN|OPEN)`
  from the kernel, which is mm0-c here.
- `--require REQUIRED.provable` prints, after the verdict, `(require REQUIRED
  FILE PROBLEM... PROVEN|OPEN)`, each problem `(differs NAME :required
  STMT :found STMT)`, `(missing NAME)`, `(not-stated NAME :error E)`,
  `(definition-differs NAME)` or `(definition-missing NAME)`. The format of `-o PROOF.cert` is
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
- The subguides' features (`io`, `arrays`, `par`, `ints`) beyond `provable guide`
  printing them.
