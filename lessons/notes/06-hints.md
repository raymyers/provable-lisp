# 6. Hints

Source: [introduction-to-hints](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____INTRODUCTION-TO-HINTS).

Hints are local where the database is global: they are attached to a named
goal of one proof. The user is not expected to anticipate them. A hint is
called for when a subgoal is not proved although the existing rules and
context should prove it.

## Form

```lisp
(defthm name
        formula
        :hints (("Goal" ...hints1...)
                ("Subgoal *1/3.2''" ...hints2...)))
```

The top goal is `"Goal"`. Its hints apply to it and all its descendants,
except the named subgoal and that subgoal's descendants, where the second set
is used. Subgoal names are read off the checkpoints or the proof output.

## The common hints

- **`:in-theory`**: the most common, enabling or disabling rules from a named
  goal downward. All the hint theories are computed from the global theory
  before the proof starts, so a subgoal's `(disable rule2)` does not also
  inherit its ancestor's `(disable rule1)`.
- **`:use`**: adds instances of named theorems as hypotheses of the goal. Not
  inherited, since it changes the formula. If the theorem used is also an
  enabled rewrite rule, it may rewrite the added hypothesis to `t`; so `:use`
  often goes with `:in-theory (disable ...)`.
- **`:expand`**: expand the given function calls whenever they are met.
- **`:cases`**: split the named goal into the listed, exhaustive cases. Not
  inherited.
- **`:induct`**: go straight to induction with the scheme the hint suggests.
  Not inherited.

## For the lessons

In this REPL, on `"Goal"` only: `:induct`, `:use`, `:in-theory`, `:expand`
(calls over the theorem's variables, no `:free`), and `:do-not-induct t`.
`test/transcripts/acl2-hints.lsp` has a small example of each of the last
three, and the compiler transcripts use `:induct` and `:use` in earnest.

Not supported: hints on any other subgoal (subgoals are not named here), and
`:cases`.

Two things to check before a lesson relies on them: whether `:in-theory` here
is inherited by pushed subgoals as ACL2's is, and whether a `:use`d rewrite
rule rewrites its own instance away, as the page warns it does in ACL2.
