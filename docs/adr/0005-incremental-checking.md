# ADR 0005: Incremental checking in the editor: chained form hashes, marks, rollback

- Status: accepted (2026-11-29)
- Date: 2026-11-29

## Context

The editor (`web/`) ran `canon check` on the whole file after every pause in
typing, in a fresh worker. An edit to the last theorem of compiler pass 01
(`bench/compiler/`) re-proved all 25 theorems: about 7 s in the wasm build,
against 0.1 s for the theorem edited. The work above the edit was thrown
away each time.

A check is a sequence of items in source order, and the logic only grows:
the `Env` appends terms and theorems, and everything else the checker
builds (the logic's tables, the prover's caches and rules, the session's
results) is a function of the items checked so far.

## Decision

1. **The unit is a top-level form.** A `defun`, `deftype`, `defthm`,
   `in-theory`, `mutual` group or `defimpl` is one unit, with the gate items
   it makes (none for a non-recursive `defun` or an `in-theory`; one per
   measure for a recursive one; one per law for an impl). The files a file
   imports come first, as in the gate.

2. **A chained hash per unit** (`gate::units_of`): of the previous unit's
   hash, the file's name and the form as read and printed (`show`), so that
   comments and layout do not count. The checker resumes at the first unit
   whose hash differs.

3. **A mark before each unit** (`gate::Stepper`): the `Env`'s lengths (terms,
   theorems, new statements), the next proof-context id, and a clone of all
   other state. That state is held in owned structs that derive `Clone`:
   `LogicState`, `ProverState`, `SessionState`, the tester's cache, and the
   gate's lines so far. Besides its `st` field, `Logic` keeps only the
   program (borrowed) and the `Env`, `Prover` only the logic (borrowed), and
   `Session` only the prover and its copy of the program; so a new field goes
   into a state struct, and the compiler makes the snapshot take it. Proofs
   live in the `Env` and are not copied.

4. **Rollback to unit k** truncates the `Env` to mark k (which also removes
   the names from its id tables), sets the context counter back, and restores
   the cloned state. A debug assertion checks the `Env`'s lengths against the
   mark.

5. **What is outside those structs.** The context counter (a static) is in
   the mark. The lossy gate's scratch copy of the program is left out of a
   clone and made again on first use; it is a copy of the input. The
   session's own copy of the program is replaced by the edited program. The
   memo tables keyed by a proof context are emptied after each unit: no
   context outlives an item, so their entries are dead, and the marks do not
   copy them.

6. **mm0-c checks the whole proof at the end**, as before. A kept unit's
   proof is in the `Env`, so reuse cannot admit a proof mm0-c has not
   checked.

7. **One code path.** `gate_with` steps the same `Stepper` without marks;
   `canon check`'s output does not change. The browser's worker keeps one
   instance across edits (`canon_update`, `canon_step`, `canon_finish`) and
   steps one form at a time, yielding to its message queue between steps.

## Can an item depend on items after it?

Yes, in four ways, and each is folded into the hash:

- A `:use` hint may cite a later theorem, which is proved on demand (this is
  how a circular citation, E013, is found).
- A hint's terms are elaborated in the whole program, so they may name a
  later def.
- Testing a theorem with an interface parameter uses every impl of the
  interface, and `vacuous-risk` and a cited law's discharge look at every
  impl, including later ones.
- `Prover::new` admits division and remainder before the first item when the
  program uses them anywhere.

The first three are covered by a form's *reach*: the last form it may depend
on. A form reaches every later form that defines a symbol it mentions (a
dotted symbol `O.le` counts as `O` and `le` too; a `defimpl` counts as
defining its interface), and, when it mentions an interface, an impl or an
interface-generic theorem or def, the last `defimpl` after it. Reach is
transitive, and covers what the forms in between reach. The hash of a form
also covers the forms up to its reach. The fourth is in the first hash:
whether the program divides. If it changes, the check starts over.

Elaboration reads the whole file first, but only for errors: a name used
before its definition is E006 rather than E002 because the later definition
exists. Any such error fails the whole load, so no unit is kept from it.

## Alternatives

- **Re-prove everything on each edit** (the old editor). Simple, but the
  wait grows with the file.
- **Snapshot the whole wasm memory per item.** No restructuring, but each
  snapshot copies the proofs (96 MB for compiler pass 01), once per item.
- **Restrict a form to what is above it** (as ACL2 events do) instead of the
  reach. It would change what `canon check` prints for a `:use` of a later
  theorem and for an impl defined after a theorem about its interface.

## Consequences

- An edit to the last theorem of compiler pass 01 is re-checked in 0.1 s
  instead of 7 s (wasm, before mm0-c). A comment-only edit checks nothing.
- An edit takes effect at the next form boundary: a long proof in progress
  finishes first.
- The marks are small: under 1 MB in all for compiler pass 01's 38 forms
  (the memo tables keyed by contexts were 7 MB a mark before they were
  emptied). The checker keeps the `Env` between edits, about 100 MB of
  proofs for that file, which a fresh check frees at its end. The heap in
  use stays the same over many edits: a rollback frees what it cut.
- `web/incremental-test.mjs` checks, for several files and edits at their
  start, middle and end, that the resumed check prints what a fresh check
  prints and gets the same verdict; the gate runs it on three examples.
- Open: the reach is syntactic and conservative (a symbol that is only a
  variable's name may extend it); a unit is a whole `mutual` group; the
  query box still loads the program in a fresh worker; a theorem whose proof
  is long cannot be interrupted.
