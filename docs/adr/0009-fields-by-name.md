# ADR 0009: Fields by name: `get`, `change` and keyword patterns

- Status: accepted (2026-12-01)
- Date: 2026-12-01

## Context

A field could be reached only by position. To read one field of a record,
or to change one, a def matched the whole constructor and rebuilt it:

```lisp
(match s ((state pc r m h) (state (+ pc 1) r m h)))
```

Field names were documentation only (`(x p)` is E002), and the guide told
users to write accessor defs. The store trials show the cost: agents wrote
accessor defs (`lft`, `rgt`, `key`, `val`, `ekey`, `tmink`) to avoid nested
patterns, and the first trial's log notes that the guide never said field
accessors do not exist.

What other Lisps do (compared before deciding):

| Lisp | Read | Functional update | Notes |
| --- | --- | --- | --- |
| Common Lisp `defstruct` | `(point-x p)` | none (`copy-point`, then `setf`) | `:conc-name` sets the prefix |
| Scheme R7RS records | the names you declare | none (setters mutate) | |
| Racket `struct` | `(point-x p)` | `(struct-copy point p [x 5])` | `struct*` patterns match by field name |
| Clojure | `(:x p)` | `(assoc p :x 5)`, `update`, `assoc-in` | untyped maps |
| ACL2 `defrec` | `(access point p :x)` | `(change point p :x 5)` | names the record: ACL2 is untyped |
| ACL2 std/FTY | `(point->x p)` | `(change-point p :x 5)` | `b*` binds `p.x` |

No Lisp makes bare field names functions. Every untyped one names the record
in the read or the update, because it cannot tell which record `p` is.
Canon's checker can, so one generic form serves every record.

Generated names were considered and rejected. `point-x` is ambiguous: a type
`a-b` with field `c` and a type `a` with field `b-c` both give `a-b-c`
(extraction's E040 already meets this). `point->x` cannot collide, but
reads as a Scheme conversion (`string->list`) or as the function type
`(-> A B)`. `point.x` would reuse the interface-method dot (`O.le`) for
another meaning. A separate `defstruct` form (one name for the type and its
constructor) was discussed and deferred.

## Decision

1. **`(get e :f)`** is the field `f` of `e`. It elaborates to
   `(match e ((c .. f ..) f) ..)`, one case per constructor of `e`'s type.

2. **`(change e :f v :g w ..)`** is `e` with the fields named replaced. It
   elaborates to `(match e ((c x1 _ x3) (c x1 v x3)) ..)`. The new values
   are in the scope of the `change`, not of the pattern: a pattern variable
   takes the field's name unless that name is in scope (or a constructor,
   def or built-in), when it gets a numeric suffix, so `(change s :pc regs)`
   with a parameter `regs` is not captured.

3. **Keyword patterns** `(c :f p ..)` match constructor `c` and the fields
   named, in any order. Each field left out is `_`. A pattern is all
   positional or all keywords.

4. **Unions.** `get` and `change` on a type with several constructors need
   the field in every constructor, at one type (E004 with `:missing` the
   constructor without it, pointing to a `match`). Returning `Maybe`, or a
   default value as ACL2's accessors do, would hide partiality, and a
   theorem would quietly be about the default.

5. **The type decides the constructors.** When `e`'s type is not known yet
   where the form is elaborated, the one type with a field `f` decides it.
   Otherwise the form is E003, asking for a type.

6. **Sugar only.** The forms elaborate to `Expr::Match` and `Expr::Ctor`, so
   the prover, the kernel, the MM0 encoding, evaluation and extraction never
   see them. `get` and `change` are reserved like `match` (E011 for a def of
   either name). The store trials' own `get`, a map lookup, is renamed
   `lookup` in their `.canon` files.

The code is `rust/src/elab/fields.rs`. The cases are
`test/spec/31-fields.canon`.

## Consequences

- One field is read or changed without restating the others, and a `match`
  on a union names only the fields it uses.
- Checkpoints show the elaborated `match`, not `get` or `change`: the forms
  do not survive elaboration. Printing them back would need the source form
  kept on the `Expr`.
- `(= (change s :pc (get s :pc)) s)` was stuck at first, and so was the
  same theorem written with a plain `match`. The cause was the type
  predicate of a tagged type: it checked the tag, the field types and the
  final NIL, but not that the inner cells are conses. So
  `(cons 'state (cons 5 nil))` passed as a `State`, with its missing fields
  read as NIL, a valid Bool or List, and the value rebuilt from its fields
  differs from it. A type whose fields are all `Nat` did not show this,
  since `(integerp (car y))` makes `y` a cons. Tagged predicates now require
  each field's cell to be a cons (`pred_body`, `rust/src/logic.rs`), as
  nilcons predicates already did. Such theorems prove, and every benchmark
  holds its baseline.
- There is no nested update (Clojure's `assoc-in`). Nested `change` calls do
  it.
- `get` is a name agents reach for (a map lookup, in all three store
  trials). They now get E011, whose message suggests another name.
