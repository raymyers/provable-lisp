# 7. A few system considerations

Source: [introduction-to-a-few-system-considerations](https://www.cs.utexas.edu/~moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____INTRODUCTION-TO-A-FEW-SYSTEM-CONSIDERATIONS).

This page is about the mechanics of a real ACL2 session. Little of it applies
to our REPL, but a learner who moves to ACL2 needs it.

## Highlights

- ACL2 runs in a host Common Lisp ("raw Lisp"). New users should stay out of
  raw Lisp, where system functions can be redefined.
- Most people work in Emacs or the ACL2 Sedan (Eclipse), which guard against
  common mistakes such as editing input the Lisp reader has already consumed.
- **Interrupting** a proof depends on the interface: ctrl-c, ctrl-c ctrl-c in
  an Emacs shell, a button in the Sedan.
- **The prompt tells the state.**
  - `ACL2 !>`: the `ACL2` package, with guard checking on.
  - `ACL2 >`: guards ignored; evaluation is by the axioms alone. Switch with
    `:set-guard-checking nil` / `t`. The page suggests typing `(car 7)` at
    both.
  - A `p`, as in `ACL2 p!>`: program mode, where `defun` makes runnable
    functions with no axioms, and they cannot be used in theorems.
  - `ACL2 !>>`: a nested `ld` loop; `:q` pops one level, `:abort!` goes to the
    top. `:q` at the top drops into raw Lisp; `(lp)` comes back.
  - `1 ACL2 >`: inside the break-rewrite facility (`:brr`). Events made there
    are lost on exit; leave with `:abort!`.
- **Keyword commands**: `:u` undoes the last event and `:ubt rev` undoes back
  through `rev`; they abbreviate `(u)` and `(ubt 'rev)`.
- Type events into a script, not straight into the shell: they are forgotten
  otherwise, and a multi-line command cannot be edited once part of it is
  read.

## For the lessons

- Here the buffer is the script and every edit re-runs it, so interrupting,
  undoing and prompts have no counterpart. One short "when you move to ACL2"
  section can carry this page.
- The guard-checking point does bear on what learners see: this REPL
  evaluates by the axioms, like `ACL2 >`. So `(car 7)` gives `nil` here,
  where ACL2's default prompt reports a guard violation.
