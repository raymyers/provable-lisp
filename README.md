# cannon-lisp

The starting point for Canon (`cannon-lisp-core.md`): a typed Lisp whose
programs, specs and proofs are checked, with MM0 as the final verifier.

This directory began as a copy of `../nqthm-repl` (commit 37993f65) and
is now developed independently. It does not import anything from
`nqthm-repl`. The base theories it builds from are kept in `theories/`
(copied from `../examples/{acl2,nqthm}.mm{0,1}`), so the Canon base logic
can diverge from those. The verifier itself is still `../mm0-c`, compiled
to WebAssembly by `build.sh`. The implementation language can change,
but whatever replaces it must build to wasm and emit `.mmb` for `mm0-c`.

`src/canon.js` and `src/canon/` implement the `canon` command on top of
the inherited prover. The front end (reader, elaborator with type
inference, templates, interfaces, evaluator, random testing, audit) is
Canon's own; properties are proved by translating them to the ACL2-logic
prover, and `--verdict` re-checks the resulting MM0 session with mm0-c:

* values become untyped ACL2 objects: lists are conses, a datatype with
  one constant and one other constructor is `nil` or its fields consed
  together, other datatypes are tagged lists; Bool is `t`/`nil`;
* each parameter's type becomes a recognizer hypothesis, such as
  `(p-^list-^nat xs)`, and each def returning a datatype gets a proved
  type theorem;
* function and interface arguments are compiled to specialized
  first-order functions; in a generic property, interface methods and
  function parameters are uninterpreted functions (`defstub`: a def over a
  fresh constant of sort `fun`, so no axioms are added);
* proof steps become prover hints (`:induct`, `:use`, `:in-theory`,
  `:cases`, `:do-not-induct`) or separate lemmas (`have`);
* `(size x)` is a function per type, `z-<type>`, counting constructors as
  the evaluator does; a type variable's size is uninterpreted. Types
  nested through each other (`Sexp` with a `(List Sexp)` field) share one
  function with a selector, `z$<type> (i x)`;
* the prover follows the guide's unfolding rule: a recursive def opens only
  if no undecided constructor test is left over one of its own calls;
* a def admitted by a lexicographic measure is followed by `induct` through
  a scheme on its arguments packed in one value, `i$<def> (p)`; its type
  theorems are proved the same way;
* generic properties have their interface laws as MM0 hypotheses
  (`A. a A. b holds law`), see `docs/adr/0001-canon-proof-core.md`.

`test/spec/` has a feature test for each part of the Canon guide, run by
`node test/spec.mjs` against the `canon` command (`src/canon.js`).
`node test/spec.mjs --list` prints the checklist of what passes. See
`test/spec/README.md`.

`guides/` holds the subguides that `canon guide TOPIC` prints. Only `base`
is implemented; `io`, `arrays`, `par` and `ints` are designs for planned
work, marked as such at the top.

The rest of this README is the inherited `nqthm-repl` documentation and
describes the code as copied.

## nqthm-repl (inherited)

A Boyer–Moore-style prover whose every event is checked by MM0. You write
`defun` and `defthm` events; each is turned into MM0 definitions and
theorems with explicit proofs, appended to a base theory, and the whole
session is re-checked by `mm0-c` compiled to WebAssembly. It runs in Node, as a
command-line REPL. (The browser editor and lesson view of `nqthm-repl`
were removed from this copy.)

There are two base logics:

* **ACL2** (the default, and the one the lessons run): the
  logic of Kaufmann and Moore, "A Precise Description of the ACL2 Logic"
  (1998), `examples/acl2.mm0` / `.mm1`. False is `nil`, `(car nil)` is
  `nil`, numbers are ACL2 numbers, measures are ordinals. See "The ACL2
  logic" below.
* **Nqthm**: Boyer and Moore's logic, `examples/nqthm.mm0` / `.mm1`. False
  is `f`; numbers are the naturals. It is where this prover started, and is
  still available from the command line (`--logic nqthm`) and exercised by
  the transcripts that do not name a logic.

The surface syntax follows ACL2 (the logic is Nqthm's; see Syntax below):

```lisp
(defun app (x y)
  "Concatenate two lists."
  (if (consp x) (cons (car x) (app (cdr x) y)) y))

(defthm app-assoc
  (equal (app (app x y) z) (app x (app y z)))
  :hints (("Goal" :induct (app x y))))
```

Input is case-insensitive (as in Nqthm) and output is printed in lowercase.

Node 18 or later is needed; `nix develop` at the repository root provides it.

```
./build.sh                           # nqthm.mmb (mm0-rs), wasm/ (emcc)
node src/cli.js                      # command-line REPL
node src/cli.js examples/acl2/lists.events
node src/cli.js --logic nqthm examples/lists.events
```
A form that is not an event is evaluated, as at the ACL2 prompt:
`(app '(a b c) 27)` prints `(a b c . 27)`. Evaluation simplifies the
ground term to a constant and records `(equal term value)` as a local
theorem, so values are checked by `mm0-c` too.

Macros: `defmacro` (with `&optional`, `&rest`/`&body`, `&key`, `&whole`,
backquote), program-mode helpers `(defun f (..) (declare (xargs :mode :program)) ..)`,
`defconst`, and `progn`. Macro bodies and program-mode functions run in a
small evaluator for program-mode Lisp (`src/lisp.js`); it is not trusted,
since whatever a macro expands to is processed (and proved) like ordinary
input. Logic-mode functions can be called from macros too.

`table` events and `make-event` (whose code can read tables with
`(table-alist 'name (w state))` and returns `(value event)`) let event
generators consult a registry, as FTY does. `include-book` loads books from
`books/` (by their system names, e.g. `"centaur/fty/top"`); books are
fetched before the events run.

FTY: `books/centaur/fty` is an adaptation of the community books' FTY
library (`deffixtype`, base types, `defprod` with the `:alist`, `:list`,
`:tree` and `:fulltree` layouts, `deflist`, `deftagsum`, `make-`/`change-`
macros, `-case`, recursive sums with a `-count` measure), written as
macros in this dialect. Every generated definition and theorem is proved as
usual. Not yet: `deftranssum`, `defalist`, `equal-of-<prod>`, mutual
recursion (`deftypes`). See the header of `books/centaur/fty/deftypes.lisp`,
`test/transcripts/acl2-fty.lsp`, and `test/transcripts/acl2-fty-aexpr.lsp`
(an expression AST: an evaluator, an operand-swapping transformation, and
proofs that it preserves the value and is an involution up to `aexpr-fix`).

## Lessons

`lessons/` holds the ACL2 tutorial lessons from `nqthm-repl` (Markdown, one
file per lesson, listed in `lessons/index.json`, format described in
`src/lesson-format.js`). Their viewer was removed with the rest of the web
part; they are kept as a regression suite. `node test/lessons.mjs` runs
every lesson through the prover with the lesson's own answers and fails if
a cell does not behave as the lesson says (a `run` cell that is not
accepted, an answer that does not reach its goal, an `expect=fail` cell
that succeeds). `lessons/typed/` has the same lessons in typed Canon;
`node test/lessons.mjs --typed` runs them with the Rust `canon` and also
checks the outputs they quote.

`lessons/README.md` lists the sources (the ACL2 tutorial, adapted under its
BSD license).

## Syntax

* Events: `defun` (docstring, `(declare (xargs :measure m))`; `:guard` and
  similar are ignored with a warning) and `defthm` (`:rule-classes nil`,
  `:induct term`, and `:hints (("Goal" ...))` with `:induct term`,
  `:use` of theorem instances, `:in-theory` for that proof only,
  `:expand` of calls of recursive functions, and `:do-not-induct t`). Nqthm's `defn` and `prove-lemma` are accepted too.
  Hints for subgoals other than `"Goal"` are not supported.
* Forms: `if`, `cond`, `case`, `let`, `let*`, `and`/`or` (any number of
  arguments), `list`, `list*`, `cadr` and friends, `quote`, and backquote
  with `,` and `,@` (the latter needs a two-argument `append`).
* Constants: numbers, negative numbers (the `minus` shell), literal atoms
  `'a`, lists `'(a b . c)`, `t`, `f`, `nil`.
* Aliases whose meaning is exactly the Nqthm function: `consp` (`listp`),
  `atom`/`endp` (`(not (listp x))`), `natp` (`numberp`), `zp` (`zerop`),
  `nfix` (`fix`), `null` (`(equal x 'nil)`), `acl2-count` (`count`).
  Arithmetic is spelled `plus`/`lessp`: Nqthm treats negative integers as 0
  there, so `+` and `<` are deliberately not aliases.
* **False is `f`.** `nil` is a literal atom and counts as true, so
  `(if nil a b)` is `a`; the prover warns when `nil` is used as a test.

## The ACL2 logic

`examples/acl2.mm0` transcribes the paper's primitive constants and
functions (Tables 2 and 3) and Axioms 1–95, numbered as in the paper,
on the same first-order MM0 prefix as the Nqthm theory. Induction is
transfinite induction on `e0-ord-<`, and definitions use well-founded
recursion, as for Nqthm. Deliberate differences, all of which keep the
theory sound relative to the paper:

* `*common-lisp-symbols-from-main-lisp-package*` (Appendix B, not in the
  paper's PDF) is an uninterpreted constant: a weakening.
* Numerals in the axioms are binary (`B0`/`B1`), provably equal to the
  paper's `(+ 1 ..)` chains; the REPL writes `'n` as in the paper.
* The induction axiom covers all MM0 formulas (stronger than the
  quantifier-free rule, but true in the intended model).
* Four axioms that are **not in the paper**, marked so in the file:
  `INTEGERP_PLUS`, `INTEGERP_STAR`, `INTEGERP_MINUS` (the integers are
  closed under `+`, `*` and unary `-`) and `INTEGERP_discrete` (no
  integer lies strictly between 0 and 1). ACL2 builds these into its type
  reasoning and linear arithmetic; as far as I can tell Axioms 1–95 do not
  imply them (half-integers can be `integerp` in a model). They are what
  `(zp n)`/`(- n 1)` recursion needs. This is a strengthening, true in
  the intended model.

`examples/acl2.mm1` proves the lemma library the prover uses, from the
axioms: booleans, the type disjointness lemmas, `(car nil) = nil`, and
enough of the field and order axioms to show that `acl2-count` decreases
on `car`/`cdr` of a cons and that `acl2-count` is an ordinal.

The ACL2 dialect has `+ - * / < <= > >= 1+ 1-`, `zp natp nfix`,
`atom endp null eq`, strings, keywords, and `and`/`or` returning values
(`(and p q)` is `(if p q nil)`). Current limits:

* Recursion must be on `car`/`cdr`, or have a `:measure` whose
  conjectures the prover can check, such as `(nfix n)` for `(zp n)` /
  `(- n 1)` recursion.
* Arithmetic is linear arithmetic over the ordered field, plus one integer
  step (`(< x y)` between known integers is tightened to
  `(<= (+ x 1) y)`); products are atoms.
* Only `:rewrite` rules; no `:cases` hints, and `:expand` takes calls over
  the theorem's variables only (no `:free`).

## Trust

Nothing in `src/` is trusted. The REPL is a proof *producer*; soundness
rests on

* the base theory: `nqthm.mm0` or `acl2.mm0` (see `examples/`), and
* `mm0-c`, which checks the generated `.mmb` against the generated `.mm0`.

The generated `.mm0` (base theory plus the definitions and theorems of the
events) is what states *what* was proved; it is printed in plain prefix
syntax so it can be reviewed. Internal lemmas (recursion equations,
congruences, type prescriptions, measure conjectures, pushed subgoals) are
`local` and appear only in the `.mmb`.

## How events become MM0

* `(DEFN F (X1 .. Xn) body)`, non-recursive: `def F (X1 .. Xn): obj = body`.
* Recursive: arguments are packed as a tuple `CONS X1 (CONS X2 ..)`, and
  * `def F_fn: fun = wfrec g x (lam v measure) body_g`,
  * `def F (X1 .. Xn): obj = app F_fn (tuple)`,
  * local theorem `F_fn_eq`: the recursion equation, proved with
    `wfrec_eq`; its side condition is the termination proof;
  * theorem `F_def`: `F X1 .. Xn = body`, and a congruence lemma `Feqd`;
  * a type prescription (`F` always returns a number / `T` or `F`), when
    one can be guessed and proved.
* The measure is `(COUNT x)` of an argument that every recursive call
  decreases with `CAR`/`CDR`/`SUB1`/... under a matching test (in ACL2,
  also chains such as `(car (cdr x))` under `(consp x)`, and tests under
  `and`/`or`), or an
  explicit hint `((LESSP m))` / `((ORD-LESSP m))`, whose measure
  conjectures are proved by the prover.
* `(PROVE-LEMMA NAME (REWRITE) term)`: theorem `NAME: holds term`.
  Equations, possibly under `IMPLIES` hypotheses, become (conditional)
  rewrite rules; other lemmas become `p -> T` rules. In the ACL2 logic a
  theorem `(iff lhs rhs)` is a rule that rewrites `lhs` where it is the
  test of an `if` (so in hypotheses and under `not`, `and`, `or`), as
  ACL2's propositional equivalence rules do.
* Quoted constants: numbers are `ADD1` chains; a literal atom `'A` is
  `(PACK '(65 . 0))` as in Nqthm, introduced as a named definition `Q_A`.

## What the prover does

* Simplification: shell axioms, recognizers and type prescriptions,
  disequality of distinct constructor terms, `IF` normalization (lifting,
  contextual simplification of branches), opening of non-recursive
  definitions, opening of recursive functions (including `PLUS`/`LESSP`)
  when the top test is decided, rewrite lemmas (discharging hypotheses by
  simplification), and facts from the context (equations, `IMPLIES`).
  The context's equations are closed under congruence by ground
  completion: each side is normalised by the other equations, and a
  changed equation is added with its proof. So `(len x) = 3` and `x = y`
  also give `(len y) = 3`.
  Permutative rewrite lemmas (whose sides are the same up to renaming
  variables, such as commutativity) are applied only when the result is
  smaller in a fixed term order (ordered rewriting).
  In ACL2: linear arithmetic; `(equal x y)` for numbers with the same
  normal form (associativity, commutativity and cancellation of `+`,
  associativity and commutativity of `*`); numeric types from the context
  (an integer is rational, a rational is a number and not a
  complex-rational, ...); type prescriptions, so that a function whose
  every branch returns a number is proved to return a number when it is
  defined; a proved theorem `(integerp (f x ..))`, `(rationalp (f x ..))`,
  `(acl2-numberp (f x ..))` or `(booleanp (f x ..))` is used as a type
  prescription for `f` (so an integer-valued function is also known to be
  a number, and a true boolean-valued call equals `t`); and `e0-ord-<` on
  counts as `<`. Linear
  arithmetic (`src/logic/linear.js`) proves `(< x y)` or its negation by
  contradiction from the context facts `(< a b)`, `(<= a b)`,
  `(equal a b)` and `(<= 0 (acl2-count u))`. Fourier–Motzkin elimination
  finds a Farkas combination (unverified JS). The proof replays it: each
  fact becomes `(< N 0)` or `(<= 0 N)`, for `N` a normal form (a sorted sum
  of atoms and negated atoms). The facts are added the number of times the
  combination says, and the sum is normalised to 0, which gives `(< 0 0)`.
  The normaliser only uses identities that hold for every object; `fix`
  covers non-numbers. It reasons over the ordered field of ACL2 numbers,
  with one integer step: when no combination exists, `(< x y)` between
  known integers is tightened to `(<= (+ x 1) y)` by `INTEGERP_discrete`
  and the search is repeated. It treats products as atoms.
* Induction following a recursive function in the goal (or an
  `(INDUCT (F ...))` hint): on `COUNT` (`count_ind`), or on the function's
  explicit measure (`meas_ind`), with one hypothesis per recursive call;
  calls under different tests give a case split on the tests, with the
  hypotheses of the calls of each case. Arguments other than the measured
  one that change in the recursion (a machine state, a counter) are
  generalized: the induction predicate is `A. s (holds p)`, so each
  hypothesis is instantiated with the arguments of its call. An induction
  hypothesis `(implies h c)` whose `h` follows from the goal's own
  hypotheses (e.g. by linear arithmetic) is used once those are assumed,
  and in ACL2 each case-split test is also assumed in simplified form, so
  that a type's kind function, once opened, still meets the case's facts.
  `test/transcripts/acl2-fty-compiler.lsp` uses all of this for McCarthy and
  Painter's compiler correctness theorem.
  In each case the induction hypotheses are first tried as hypotheses of
  the goal, `(implies ih1 (implies ih2 goal))`, as ACL2 does, and only then
  as facts of the context.
  `test/transcripts/acl2-imp-compiler.lsp` is a compiler from IMP (with
  `while`) to a stack machine with jumps; the same events, with the same
  hints, pass in ACL2 8.6 (`notes/imp-real-acl2.lisp`).
  `test/transcripts/acl2-fold.lsp` is constant folding for the same
  expressions (`notes/fold-real-acl2.lisp` in ACL2).
* When a proof fails, the message lists checkpoints as ACL2 does: each
  goal that is left after simplification, as a clause `(implies (and ..)
  ..)` under the tests of its case. These are what to read when looking
  for the missing lemma; `:do-not-induct t` shows them for the goal before
  any induction.
* A case that simplification cannot finish is pushed out as a separate
  lemma (with its case hypotheses), after generalizing a non-variable term
  that blocks induction, and proved by its own induction.

## Limitations

* No `ADD-SHELL`, no destructor elimination or cross-fertilization; no
  nested recursion or recursive calls in `IF` tests; induction varies one
  variable (others are held fixed), so accumulator lemmas need care.
* Ordinal (`ORD-LESSP`) measures are supported in principle, but the
  prover often cannot prove their conjectures yet.
* The base `nqthm.mmb` is loaded with its debugging index (~230 KB), since
  the REPL needs the names; the session `.mmb` it writes has no index.

## Files

* `src/mmb.js` — MMB reader/writer. Note: `mm0-c` and `mm0-rs` put the
  unify stream of a term/theorem *inline* after its arguments, while
  `mm0-c/mmb.md` documents a pointer; this follows the implementations.
* `src/env.js` — terms and theorems, hash-consed expressions, the kernel
  (`use`: apply a theorem by matching), proof emission (with heap sharing,
  so equal expressions are pointer-equal for the checker), new
  declarations, snapshots for undo.
* `src/prover.js` — the prover: front end, `defun`, simplifier, induction.
* `src/lesson-format.js` — the lesson format (used by `test/lessons.mjs`).
* `src/logic/nqthm.js`, `src/logic/acl2.js` — the logics: base theory
  files, constants, types and constructors, surface syntax, quoting and
  printing of constants, measures, and the names of the lemmas the prover
  uses. `src/logic/index.js` lists them.
* `src/lisp.js` — the macro evaluator (program-mode Lisp).
* `src/books.js`, `books/` — books for `include-book` (the FTY adaptation).
* `src/sexp.js` — reader (with source positions).
* `src/incremental.js` — Proof General–style incremental checking.
* `src/check.js` — runs `wasm/mm0c-web.mjs` on in-memory buffers.
* `src/cli.js` — the command line.
* `test/transcript.mjs` — transcript tests: `node test/transcript.mjs`
  runs `test/transcripts/*.lsp` (forms with `;=> value`, `;=> ok`, `;=> error`
  expectations, known failures marked `; xfail:`), re-checking with `mm0-c`
  after every form. `acl2-tours.lsp` has the examples of the ACL2 tours.
* `build.sh` — rebuilds the generated assets.
