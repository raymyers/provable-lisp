# ADR 0004: Mutual recursion as ACL2 has it: a clique, a flag function, flag induction

- Status: accepted (2026-11-29), plan `docs/plans/0003-waterfall-plan.md` M9.3
- Date: 2026-11-29

## Context

M9 ports a compiler pass over a mutually recursive expression family
(tiny-verified-compiler, `compiler/fty-family/`): an `Expr` type with fields
of type `(List Expr)` and `(List (Bind Expr))`, a language predicate written as
three functions that call each other, a pass written the same way, and a
`defret-mutual` theorem about the pass. Canon had no mutual recursion: a def
came before its use (E006), and recursion through `map` is E008 (M9.2). The
type predicates of such a family did not exist either: a field of a type
nested through the parent had no predicate, so a value's type said nothing
about its parts.

ACL2 has `mutual-recursion` (and the `defines` macro): a clique of defuns,
admitted together with a measure per member, each call of any member
decreasing. Its induction is by a *flag* function (`make-flag`): one function
of all the members' arguments and a flag that selects one, whose induction
scheme follows every member; `defthm-flag` and `defret-mutual` prove one
theorem per member together by it.

## Decision

1. **Surface.** `(mutual (defun f ..) (defun g ..) ..)`. Inside the form every
   member is visible in every body; outside it, definitions still come before
   use. A call of any member is recursive (measure items, E009 for nested
   recursion across the group). Members take no function or interface
   parameters, do not return `IO`, and have no `:measure`.

   `(mutual (defthm a ..) (defthm b ..) ..)` is a group of theorems proved
   together. The same keyword: in ACL2 the two are different macros, but in
   Canon both say "these call each other".

2. **Admission: a flag function, one per group** (`Logic::admit_flag_group`).
   The members' bodies become one function `m_f (s1 .. s(n-1) m r1 .. rw)` that
   dispatches on Boolean selectors (`IF s1 body_1 (IF s2 ..)`), its argument
   `m` the one the selected member recurses on and the `r`s its other
   arguments. It is admitted by the existing well-founded recursion with the
   structural measure on `m`: every call of a member passes a CAR/CDR chain of
   the caller's `m` under a cons test. Each member is then an MM0 def
   (`c_g x.. = m_f NIL .. T .. xj ..`) with its `_def` equation proved from the
   flag function's (`IF_T`, `IF_NIL`, conversion). The prover never sees `m_f`:
   members are ordinary recursive defs, measured on their argument. The
   measured argument of each member is searched for, as for one def.

   Boolean selectors rather than a numeric flag: the member's equation needs
   only `IF T` and `IF NIL`, no arithmetic on flags.

3. **Type families use the same mechanism.** The types nested through each
   other (the strongly connected component of "is a field type of") get
   their predicates as one such group (`p_Expr`, `p_List_Expr`, ..), and their
   size functions one group as before, now the whole component. The predicate
   of a record in a group (`(Bind Expr)`) opens as a non-recursive one does.

4. **Induction: flag induction without a flag** (`Prover::induct_group`).
   Theorems `p_i` about calls `(f_i .. v_i ..)`, `v_i` where `f_i` recurses: with
   `Q(x)` the conjunction of the `p_i[v_i := x]`, `count_ind` on `x`. Each
   theorem's cases are its def's equation at `x`; a call of a def `g` of the
   group, at argument `a`, gives `Q(a)`'s conjuncts about `g`. The conjunction
   is proved once, at a variable of its own, as a theorem; each `p_i` is its
   instance at `v_i`. The members' Bool lemmas and type lemmas (the typing walk
   closing each case) use the same induction. In the waterfall a theorem group
   is one `:induct`-like attempt: no simplification of the whole first, each
   theorem's `"Goal"` hints in force for its own cases.

5. **Not done** (recorded under M9 in the plan): a `:measure` on a member;
   generalizing the non-measured arguments a call changes (ACL2 substitutes
   all of the flag function's formals); hints on subgoals of a group; the
   advisor's view of groups. All four were done since (ADR 0006, 3.3 and
   3.4), except an induction following a group admitted by measures.

## Consequences

- The fty-family pass 01 ports with ACL2's statements and one hint, ACL2's
  `:expand` (M9.4, `bench/compiler/`).
- Nested types now have full predicates, which changes the type hypotheses
  of theorems about them (stronger: they constrain the parts).
- A member's equation is an ordinary `_def` theorem, so rules, `:expand`,
  `in-theory` and checkpoints treat members as any recursive def; a single
  member's own induction (its self-calls only) still exists, as in ACL2.
