# ADR 0010: Syntaxes: `sexpr` and `pythonic`, one-to-one

- Status: accepted (2026-12-03; the user took the row spellings, the
  reserved characters and the name rule, with `const n: T := v` and a
  space allowed before a call's parenthesis). Canon implements it (`src/canon/src/doc.rs`,
  `canon convert`), and the editor has a pythonic example and a Syntax
  button. What is left is in the plan, `docs/plans/0005-syntaxes.md`.
- Date: 2026-12-03

## Context

A file names its dialect on its first line, `#lang provable-lisp`, as a
Racket file does. The dialect has one syntax, s-expressions. Some readers
and writers want an indented syntax with infix operators, and the editor
should show a file either way, on demand.

The requirement that shapes everything below: the two syntaxes are
**one-to-one**. Every program in one has exactly one counterpart in the
other, including every feature added later, and converting is trivial in
both directions, as a lens between two views of one thing. Nothing may be
expressible in only one syntax, and a round trip may lose nothing.

The look asked for is Racket's Shrubbery notation (Rhombus), with these
changes, the user's (2026-12-03):

- a single colon between a name and its type (`x: Nat`, where Rhombus
  writes `x :: Nat`), and Python's arrow for a result type (`-> Nat:`);
- `if` is Python's, `if c:` .. `elif d:` .. `else:` ..; `|` is only for
  the constructors of a type and the cases of a `match`;
- the defining forms lose their `def`: `fun`, `thm`, `type`, `const`.

Approaches compared:

| Approach | Total for future forms | `x: T`, `-> T:` | Verdict |
| --- | --- | --- | --- |
| A grammar per form (a parser that knows `defun`, `match`, ..) | no: a form without a rule cannot be written | yes | rejected: every new form would need a rule before the other syntax could say it |
| A form-blind notation (M-expressions, sweet-expressions, Wisp): `f(a, b)` for `(f a b)` and nothing else | yes | no: `(x Nat)` is a list like any other, so it is `x(Nat)` | rejected alone: it is not the look asked for |
| **Both: a form-blind plain layer, and a table of sugar over it** | yes, by the plain layer | yes, by the table | chosen |

A prototype of the chosen design (a JS script, since replaced by canon's `doc.rs` and removed,
a reader and a printer for each syntax) converts every readable chunk of
the repository's corpus to pythonic and back: 699 chunks of `test/spec`,
Base, the trials, the benchmarks and the examples, with their comments. The
only files it refuses are not Provable Lisp (extracted Common Lisp) or are
unreadable on purpose. It also wrote the pythonic halves of the sample pairs.

## Decision

### 1. The `#lang` line takes arguments

```
#lang provable-lisp                       ; sexpr, the default
#lang provable-lisp :syntax sexpr         ; the same
#lang provable-lisp :syntax pythonic
```

- After the dialect come keyword and value pairs. `:syntax` is the only
  keyword so far, and `sexpr` and `pythonic` its values. Another keyword or
  value is E001 at the line.
- A file without the line is sexpr, as now.
- In a pythonic file `#` starts a comment, so the `#lang` line must be the
  file's first line. A sexpr file may still have comments before it; the
  canonical layout puts the line first in both.
- Each file has its own line. A file imports files of either syntax. The
  extension is `.provable` for both (the user, 2026-12-04; it was `.lisp`,
  which is still read: the checker does not look at a file's suffix; plan 0006
  made the tool `provable`, and this ADR keeps the names of its day).

### 2. One reader per syntax, one tree

Each syntax has a reader that produces the same forms (`Sexp`, with the
positions errors need). Everything after the reader is unchanged and does
not know which syntax a file was in: the elaborator, the prover, the
kernel, extraction, `--require`. A new language feature is written against
the tree, as now, and is in both syntaxes at once.

What the tool prints stays s-expressions (gates, checkpoints, errors,
suggestions): that is the tool's protocol, and the spec cases compare it.
Showing a term of the output in the file's syntax is a printer call, which
the editor can make (plan, phase 4).

### 3. What a conversion keeps: the document, not the layout

The unit of conversion is the **document**: the `#lang` arguments, the
forms, and the comments and blank lines, each attached to a form or a part
of one.

- A comment on its own line belongs to the next element (*before* it). A
  comment at the end of a line belongs to the outermost element that ends
  on that line (*after* it). A comment with no element after it in its list
  belongs to the list (*before its close*), as does a comment after a
  list's last element when the close is on a later line.
- A blank line is kept as one blank line before the element it precedes.
- A comment's leader keeps its length: `;;; x` is `### x`.
- Line breaks and indentation are not part of the document. Each syntax has
  one canonical layout (78 columns), and a conversion prints it.

So for a document `d`, with `read` and `print` for either syntax:

1. `read(print(d)) = d`, in each syntax. Nothing is lost, comments included.
2. `print(read(text))` is the canonical layout of `text`, and is a fixed
   point: canonical text converts to the other syntax and back to itself,
   character for character.

`canon convert FILE --to SYNTAX` prints FILE in SYNTAX. To the file's own
syntax it is a formatter. A file with a reader error (E001) does not
convert.

A hand-made layout does not survive a round trip (it comes back canonical).
The editor softens this: it keeps the text of the syntax it converted from,
and puts it back unchanged if the other view was not edited.

### 4. Pythonic, the plain layer: every list has a spelling

These rules know no form. They alone make the conversion total, for
today's forms, tomorrow's, and lists that are no program at all.

| sexpr | pythonic | Rule |
| --- | --- | --- |
| `foo` `12` `-3` `"s"` `:key` | the same | An atom is spelled the same in both. |
| `(f a b)` | `f(a, b)` | A list with a symbol first is a call. The `(` follows the name (see below for a space between them). |
| `(a b)` where `a` is no symbol, `()` | `[a, b]`, `[]` | Any other list is in brackets. Brackets may spell any list: `[f, a, b]` reads as `(f a b)`. |
| `(+ a b c)` | `a + b + c` | A call of an operator with two or more arguments is infix, with spaces. `(- x)` is `-(x)`. |
| `(f :k v :flag)` | `f(:k v, :flag)` | A keyword is followed by its value without a comma. This is spelling only: the list is flat in both. |
| `; text` | `# text` | Comments. |

- **Operators** are `->`, `??`, `or`, `and`, `= < <= > >=`, `+ -`,
  `* / %`, each group binding tighter than the one before. One operator
  chains: `a + b + c` is `(+ a b c)`. A nested call of the same group needs
  parentheses, `(a - b) - c`, and two operators of one group never mix
  without them. An operator alone is an atom: `apply-op(+, a, b)`.
- **Parentheses** that follow no name group, and are not in the tree.
- **A space before a call's `(` is read** (`f (a, b)` is `f(a, b)`),
  though the canonical layout never writes one. Three places keep the
  space meaningful, because there a parenthesis after a symbol groups:
  after an operator (`a - (b)` against `-(b)`), after a keyword
  (`:k (v)` against `:instance(thm)`), and between the two heads of an
  `impl` (`impl A (B)` against `impl A(B) C`). A `(` that starts a line
  of a block starts an item, and is no call's.
- **Inside parentheses and brackets, line breaks are free.** Elsewhere an
  item is its line and the lines after it that are indented more than the
  line it starts on (and are no block: a block follows a `:`). So a long
  expression goes on without parentheses:

  ```
  thm t(xs: L):
    first_condition(xs) and
        second_condition(xs)
  ```
- **A call too long for its line** breaks after `(`, one argument to a
  line. An infix expression too long for its line, on a line of its own,
  goes on over lines indented four more, the operator ending each line
  (it may also start one, when read). Where it has no line of its own (an
  argument, a keyword's value) or an operand carries a comment, it is
  written as a call, `=(`..`)`.
- **An operator's character ends a name.** `a+b` is `a + b` and
  `rev(xs)=xs` is `rev(xs) = xs`: a name stops at `+ - * / % = < >`, at
  `??` and at `:=`, and a run of operator characters is one token (`<=`,
  `->`). A `-` before a digit starts a number unless it touches what is
  before it: `f(-1)` and `a - -1`, but `x-1` is `x - 1`.
- **Backticks hold a symbol as sexpr writes it**: `` `string->list` ``,
  `` `1+` ``, `` `*global*` ``, `` `my_name` ``. That is the way to write
  the names pythonic would read otherwise (they have an operator's
  character, or a `_`, see decision 6). The canonical layout uses
  backticks only for those.

### 5. Pythonic, the sugar: a table over the plain layer

A form whose shape fits a row is written the row's way. The rows:

| sexpr | pythonic |
| --- | --- |
| `(defun f ((x T) ..) R item ..)` | `fun f(x: T, ..) -> R:` and a block |
| `(defthm n ((x T) ..) item ..)`, `deftest`, `defprop` | `thm n(x: T, ..):` and a block; `test`, `prop` |
| `(defconstant n v)`, `(defconstant n T v)` | `const n := v`, `const n: T := v` |
| `(deftype H ctor ..)` | `type H` and one `\| ctor` per constructor; a constructor's fields are `c(x: T, ..)` |
| `(defalias H T)` | `alias H: T` |
| `(definterface H member ..)`, `(defimpl N I member ..)` | `interface H:`, `impl N I:` and a block; a member `(m ((x T) ..) R item ..)` is `m(x: T, ..) -> R`, with `:` and a block when it has a body |
| `(mutual item ..)` | `mutual:` and a block |
| `(match e (p item ..) ..)` | `match e` and one `\| p: item` per case |
| `(if c a b)` | `if c:` a block, `else:` a block; as a value, `if c: a else: b` |
| `(if c a (if d x y))` | `if c:` .. `elif d:` .. `else:` .. |
| `(let ((x e) ..) item ..)` | as the last item of a block: the lines `x := e, ..` and, after them, the body's; elsewhere `let x := e, ..:` and a block |
| `(fn (x ..) e)` | `fn(x, ..): e` |
| `(:instance thm (x e) ..)` | `:instance(thm, x: e, ..)` |
| `:use (a b)`, `:do-not (..)`, `:rule-classes (..)` | the value in brackets: `:use [a, b]` |

```
type Tree(A)
| leaf
| node(left: Tree(A), val: A, right: Tree(A))

fun insert(O: Order(T), x: T, xs: List(T)) -> List(T):
  match xs
  | nil: list(x)
  | cons(h, t):
    if O.le(x, h):
      cons(x, xs)
    else:
      cons(h, insert(O, x, t))

thm len-app-twice(xs: List(A)):
  len(app(xs, xs)) = 2 * len(xs)
  :hints [["Goal", :use [:instance(len-app, xs: xs, ys: xs)]]]
```

- **A row's keyword is spelling.** `fun` is how pythonic writes the form
  `(defun ..)`, and only there. The symbol `defun` anywhere else is
  `defun` in both, and the sexpr symbol `fun` is `fun` in both: `(fun f)`
  is `[fun, f]`, and `(g fun)` is `g(fun)`. So the keywords are no
  renaming of names, and a variable may be called `type` or `test`.
- **A block** is the items after a `:`, each on its own line, indented
  more than the line its form starts on; or one item on the `:`'s line. A
  keyword and its value share a line, `:measure hi - lo`.
- **Alternatives** (`|`, in `type` and `match`) are on the form's line,
  or each on a line of its own with the `|` in the column where the form
  starts.
- **A form may start after a colon**, on that line (`fun f(x: T) -> Nat:
  match x`). Its `|` lines, or its `elif` and `else`, are then indented
  more than the line it starts on (and an `if`'s blocks more than its
  `else`). The canonical layout starts such a form on a line of its own.
- **A `let` at the end of a block has no keyword and no block of its
  own** (the user's change, 2026-12-04): its bindings are lines `x := e`
  in the block's column, and its body is the rest of the block. It is
  still one `(let ..)` list. The bindings of one let are joined by
  commas, on one line or with the comma ending each line; a binding
  line without a comma before it starts a let inside the body:

  ```
  fun f(n: Nat) -> Nat:          (defun f ((n Nat)) Nat
    a := 1, b := 2                 (let ((a 1) (b 2))
    c := a + b                       (let ((c (+ a b)))
    g(a, b, c)                         (g a b c))))
  ```

  A let that is not the last item of a block (an argument, a top-level
  form, a theorem's statement with hints after it) keeps `let x := e:`
  and its block. That form is read anywhere; the canonical layout writes
  it only there. A block that ends in a binding line is an error.
- **`if`** on a line of its own is written over lines, with `elif` and
  `else` in its column. An `if` in the else place is always an `elif`.
  Inside an expression it is `if c: a else: b` on one line. A comment
  before an `elif` is before that inner `if`; one before `else:` is
  before the else part.
- **A row is only spelling.** The reader maps it to the list of the left
  column and nothing else. It checks no types and knows no semantics: a
  `defun` with a wrong body converts as well as a right one.
- **A list that does not fit its row is written plainly.** `(if a b)` has
  no third part, so it is `[if, a, b]`. A row's keyword is that keyword
  only where an expression follows it, so `f(if, match)` passes two
  symbols. This is why malformed and half-written programs convert too,
  and errors about them are the same in both syntaxes.
- **Where the sugar has no place for a comment** (after `defun`, before a
  name), the form is written plainly, in brackets, which hold a comment
  anywhere. Where a part has no line of its own (a condition, an operand),
  it is wrapped in parentheses, which do too.
- **A form nested where it would be ambiguous is parenthesized**: an `if`
  as an operand, or as a part of an `if` written on one line.

`x: T` is only spelling as well: the reader takes `x: T` among any call's
arguments as the list `(x T)`. The printer uses it where the table says
(parameters, fields, `:instance`).

### 6. What keeps it one-to-one

- **The plain layer is total and the rows only replace spellings**, so
  every tree has a pythonic text. Several texts may read as one tree (as
  several layouts do); the printer picks one by the table.
- **Reserved characters.** No symbol, in either syntax, contains
  ``, [ ] { } | # ` `` or ends in `:`. Such a symbol becomes E001. Nothing in
  the corpus uses one. This is a change to sexpr too, made so that every
  sexpr symbol can be written in pythonic. (`{ }` are kept for later.)
- **A name has `_` in pythonic where sexpr has `-`** (the user,
  2026-12-03: a hyphen in a name reads as a minus there, and it is one:
  an operator's character ends a name). `rev-append` is `rev_append`,
  `:do-not` is `:do_not`. A symbol without a letter (`-`, `->`, `_`) is
  the same in both. What keeps it one-to-one is the backticks (decision
  4): a sexpr symbol that has a `_`, or an operator's character besides
  its hyphens, is written between them as it is (`` `my_name` ``,
  `` `string->list` ``), so every sexpr symbol has exactly one canonical
  pythonic spelling, and reading it gives the symbol back. Strings and
  comments are not touched. Nothing else is renamed: `=` is `=`, a keyword
  is `:key`. A row's own keyword differs (`defun` and `fun`), and that is
  part of the row's spelling (decision 5).
- **Canon's output names things as sexpr does.** An error or a gate line
  about pythonic `rev_append` says `rev-append`. The editor matches its
  items to them by the sexpr name.
- **Adding a row later breaks no file.** Text written before the row is
  still read (the plain spelling stays valid), and formatting rewrites it.

### 7. The rule for future features

1. A new form needs nothing here. It is written as a call, or in brackets,
   until it has a row.
2. A row may be added when a form deserves one. It comes with its lines in
   `test/syntax/all.*.provable`, and `shapes.*.provable` gets the lists that just
   miss it.
3. A feature that needs new *reader* syntax (a new kind of atom, a prefix
   character) defines it in both syntaxes in the same change, with the
   spelling of each given.

### 8. Testing

`test/syntax.test.mjs`, in the gate:

- **The pairs.** `test/syntax/all.sexpr.provable` and `all.pythonic.provable` are
  one file in the two syntaxes, with every form of the language; `shapes.*`
  likewise, with lists outside the sugar and comments in every kind of
  place. Each file must convert to the other as written, and to itself:
  four conversions a pair, compared as text.
- **The same gate.** `all` checks PROVEN in both, with the same output.
- **The corpus.** Every readable case of `test/spec`, Base, the editor's
  examples and the benchmarks: sexpr to pythonic to sexpr gives the
  canonical sexpr, the pythonic text is a fixed point, and the number of
  comments does not change.
- **In canon's unit tests**: random trees with random comments, for law 1
  in both syntaxes. The corpus has few comments inside forms (under 40),
  and the prototype's one real bug was a comment dropped from a parameter
  list, which only `shapes` caught.

Until canon has `convert`, the test checks that the pairs are in place and
that `all.sexpr.provable` is PROVEN, and says `todo`.

## Consequences

- A pythonic file is a full citizen: checked, imported, extracted, with
  the same errors at its own positions.
- Canon gets a formatter for both syntaxes, and sexpr gets a canonical
  layout it did not have.
- The editor's toggle is a conversion of the buffer and a change of the
  `#lang` line. The parts of the editor that read text themselves (the
  split into forms in `apps/web/forms.js`, the language server's outline
  in `library.rs`, the tree-sitter grammar) each need the pythonic
  reading. In pythonic a top-level form starts at column 0.
- The guide, the lessons and what the tool prints stay sexpr. A pythonic
  user reads checkpoints in sexpr until the editor converts them.
- Hints are mostly plain: a goal's hints are a bracketed list. Rows for
  them can come later (decision 6).
- `'x` is read as the symbol `'` and then `x`, as now, so
  `:do-not '(generalize)` is `:do-not ', [generalize]` in pythonic.
  Write `:do-not (generalize)`, or give the quote a reading of its own
  under rule 7.3.
- The guide's names for the forms (`defun`, `defthm`) are ACL2's (ADR
  0003). Pythonic's are shorter, so a pythonic reader of the guide, or of
  an error that names a form, translates `defthm` to `thm`.
- The prototype prints a whole form plainly when one comment in it has no
  place. Canon may host more comments in sugar; the `shapes` pair pins
  what it does.

## Decided by the user (2026-12-03)

- Python's `if`; `|` for `type` and `match` only; the defining forms
  without `def` (all of them: `test`, `prop`, `alias`, `interface`, `impl`
  too).
- `const n := v` and `const n: T := v`, with `:=` as in `let`.
- A space before a call's parenthesis is read.
- Names have `_` where sexpr has `-`; an operator's character ends a name,
  and backticks hold a name as sexpr writes it.
- An expression goes on over lines indented more; a form may start after
  a colon.
- Reserved characters in sexpr symbols (decision 6): the one change to the
  existing language.

Still open: canon's messages name things as sexpr does (`rev-append`,
`defthm`) for a pythonic file too. Printing them in the file's syntax is
plan step 4.
