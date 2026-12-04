# Provable Lisp: Core Guide

Provable Lisp is a typed Lisp for writing programs and the theorems they satisfy, with the prover that proves them. Its logic is Boyer and Moore's (NQTHM, ACL2): total first-order functions over datatypes, with induction. Each theorem is an ordinary Bool term, so every theorem can be run and tested before it is proved.

**Status:** the core in this guide is implemented by the `provable` command in this directory, with mm0-c as the kernel; `test/spec/` has a case for each feature. Only the `base` subguide is implemented. `io`, `arrays`, `par` and `ints` are **planned, not implemented**: their pages are designs for future work. Until they land, the only action is `print`, there is no input, and there are no arrays, parallel calls, fixed-width integers or `Nat`/`Int` conversions. This tab is v2. Compared with v1 (the next tab), the syntax is s-expressions, a property is a `defthm` that an ACL2-style waterfall proves (Theorems), and the details live in the tool's own feedback rather than in this guide.

Everything the tool prints is an s-expression in the same language you write: goals, counterexamples, suggested lemmas, certificates. Copy a checkpoint's term straight into a lemma. When this guide is silent, ask the tool (see Feedback).

## Hello, World!

```lisp
#lang provable-lisp
(defun main () (IO Unit)
  (print "Hello, world!"))
```

A file has the extension `.provable` and starts with the line `#lang provable-lisp`, as a Racket file names its language: it says which dialect of the family the file is written in, so that other dialects, with other roles, can sit beside it. Comments may come before it, and nothing else. A `#lang` naming another dialect is an error (E001), as is a `#lang` after the first form. A file without the line is read as Provable Lisp. The examples below leave it out.

| Command | What it does |
| --- | --- |
| `provable run FILE` | Runs `main`. |
| `provable check FILE` | The gate: checks the file after what it imports, and ends with PROVEN or OPEN. |
| `provable check FILE --only a,b` | Checks only those items, and what they cite (for a `defthm`, every property before it: Theorems): a quick run while working on a proof. Ends ITEMS-PROVEN or ITEMS-OPEN, never the file's verdict. |
| `provable check FILE --require REQUIRED.provable` | The trial checker: passes when FILE is PROVEN with the kernel's verdict and proves each `defthm` of REQUIRED.provable with exactly its statement (Project and Gate). |
| `provable ask FILE 'QUERY'` | Asks the checker a question (see Feedback). |
| `provable advise FILE NAME` | Proposes edits that make a failed `defthm` prove (see Theorems, Advice). |
| `provable audit FILE` | Checks how much the theorems say about the defs (see Checking the Theorems). |
| `provable explain CODE` | A short page with an example for any error code. |
| `provable guide TOPIC` | Subguides: `base` (implemented); `io`, `arrays`, `par`, `ints` (planned: designs only). |

## Terms and Definitions

```lisp
(deftype (Tree A)
  leaf
  (node (left (Tree A)) (val A) (right (Tree A))))

(defun nodes ((t (Tree A))) Nat
  (match t
    (leaf 0)
    ((node l _ r) (+ 1 (nodes l) (nodes r)))))

(defun map ((f (-> A B)) (xs (List A))) (List B)
  (match xs
    (nil nil)
    ((cons h t) (cons (f h) (map f t)))))

(defun shift ((k Nat) (xs (List Nat))) (List Nat)
  (map (fn (x) (+ x k)) xs))
```

- **Definitions** are `(defun name ((param Type) ...) ReturnType body)`. Parameters and return types are annotated; `let` bindings and type arguments are inferred. Single capital letters (`A`, `T`) are type variables.
- **Constants** are `(defconstant name value)`, or `(defconstant name Type value)`, as in Common Lisp: `(defconstant limit 100)`, `(defconstant primes (List Nat) (list 2 3 5))`. A constant is used by its bare name, `(< n limit)`, not `(limit)`. Without a Type it has its value's type, which must be determined by the value: `(defconstant none-yet nil)` is E003 and needs `(defconstant none-yet (List Nat) nil)`. The value is any expression over what comes before it, other constants included, but not the constant itself, and not an action (`IO`). In proofs a constant is a def without parameters, and a ground term: the simplifier computes it, so `(= (* 2 limit) 200)` proves by simplification, even with `limit` disabled (as ACL2 runs a disabled def's executable counterpart). Numbers are unary in the logic, so a theorem about a literal in the thousands or more may stay open: keep large constants to code that is run and extracted, not reasoned about.
- **Forms:** `(match e (pattern body) ...)` must be exhaustive, and patterns nest, with `_` as a wildcard. Also `(if c a b)`, `(let ((x e) ...) body)`, and `(list 1 2 3)`. The Bool values are `true` and `false`.
- **Types** are `(deftype Name ctor ...)` or, with parameters, `(deftype (Name A ...) ctor ...)`. A constructor is a bare name (`leaf`, `nil`) or `(name (field Type) ...)`. A type with one constructor is a record (`(deftype Point (point (x Nat) (y Nat)))`); one with several is a tagged union, each constructor with fields of its own (`(deftype Shape (circle (r Nat)) (rect (w Nat) (h Nat)) empty)`). A constructor is a function: `(point 1 2)`. **Fields by name:** `(get p :x)` reads a field and `(change p :x 5 :y 6)` is `p` with the fields named replaced. A pattern may name fields instead of listing them all, in any order, `(match s ((circle :r r) (* 3 r r)) ((rect :w w :h h) (* w h))))`, each field left out being `_`; a pattern gives all its fields by position or names each. On a type with several constructors, `get` and `change` need the field in every constructor (E004 names one without it: use a `match`). These are shorthand for the `match` they stand for, so proofs and checkpoints see that `match`. Field names are not functions: `(x p)` is E002 (`unknown function x`). `get` and `change` are built in, so a def can't take either name (E011).
- **Type aliases** name a type: `(defalias Env (List (Entry Nat Nat)))`, or with parameters `(defalias (Map K V) (List (Entry K V)))`. An alias is its expansion. `(Map Nat Bool)` and `(List (Entry Nat Bool))` are the same type, so a def that takes one takes the other: `(defun lookup ((k K) (m (Map K V))) (Maybe V) ...)`. An alias can be used wherever a type is written, and in another alias, but only after its definition. One exception: a type and an alias recursive through each other, `(deftype Tree leaf (node (kids Forest)))` and `(defalias Forest (List Tree))`, may come in either order, as the deftype defines the alias at once (it is then as if the field said `(List Tree)`). It can't refer to itself (write a `deftype` for a recursive type), and each parameter must appear in its expansion. Messages and checkpoints show the expansion. The prover and the kernel never see the alias.
- **Every type must be inhabited.** A `deftype` needs at least one constructor buildable without already having a value of the type, so `(deftype Void (loop (v Void)))` is rejected.
- **Every type gets a built-in `(size x)`**, which counts constructors, including through nested types such as `(deftype Sexp (atom (n Nat)) (seq (items (List Sexp))))`. Numbers, Bools and strings count 0. Like any def, `size` unfolds when the constructor is known, so `(size (node l v r))` is `(+ 1 (size l) (size r))` and a field is smaller than its parent by simplification. A member of a list field takes an induction on the list. So `size` works as a measure anywhere.
- **All values are first-order data,** so `=` is structural equality at every type, and anything can be printed or generated for tests.
- **Strings** are written in double quotes: `"x"`, `""`. Today a string can be a literal, a parameter or a field, and can be compared with `=`. There are no string operations yet, such as append or length. Proofs can use string literals. A literal is a constant, so two equal literals are equal, and the simplifier proves two different literals different by itself, as `(= "abc" "abd")` is false. So a lookup by a literal key in a map keyed by strings, such as `(lookup "y" (put "x" 1 (put "y" 2 empty)))`, simplifies to its answer with no lemma. In proofs, a literal may only use characters with codes 0 to 255, which is ASCII and Latin-1. A literal with any other character is an error in a proof, and the error names the character. It still runs and can be tested.
- **Function parameters are templates.** A parameter of type `(-> A B)` takes a def name or a `(fn ...)` lambda at compile time, and the lambda may capture variables. A built-in operator (`+ - * / % < <= > >= = and or not`) or a constructor (`some`, `cons`, your own) can be passed by name too: `(apply-op + a b)` is `(apply-op (fn (x1 x2) (+ x1 x2)) a b)`. Its arity and types must fit the parameter's type; otherwise the error shows the `(fn ...)` to write. Each distinct argument compiles to its own first-order function, so no function value ever exists at runtime or in the logic. In a recursive call, a template argument must be the parameter itself, or a term that does not mention the def's template parameters. Otherwise compilation would create a new function at every level. A def whose lambda captures one of its own values (a parameter, such as `k` in `shift` above, or a variable a `let` or `match` binds) runs and tests, but proofs about it are not supported yet: a theorem that needs its equation is open with E016 at the lambda. Prove the generic theorem instead, with the function as a parameter of the theorem (`(defthm map-len ((f (-> A B)) (xs (List A))) ...)`), or write the step as a named def that takes the captured value as an argument and recurses itself. A lambda in a theorem's statement may capture the theorem's variables.
- **Partial operations return `Maybe`** (`none` or `(some x)`); `(?? m d)` unwraps with a default. The only defaults in the language are arithmetic conventions: `Nat` subtraction truncates at 0, `(/ x 0)` is 0, and `(% x 0)` is `x`.
- **Definitions come before use,** except in a mutual group: defs that call each other are written together, `(mutual (defun f ..) (defun g ..) ..)` (Mutual recursion, below).

**Termination.** Recursion must terminate. The checker accepts calls where some ordering of the arguments, compared lexicographically, gets structurally smaller, and it tries the orderings itself (of up to three arguments). An induction along `(f ...)` follows such a def like any other. A recursive call may appear in an `if` test, as in `(if (< h (mx t)) (mx t) h)`; the tests around it justify it, but a test containing a recursive call does not justify the calls under it. Such a test may govern another call, as in an evaluator with fuel whose `seq` case is `(match (ev st c1 (- fuel 1)) (none none) ((some st1) (ev st1 c2 (- fuel 1))))`: each call must decrease under the other tests (here fuel does), and the first call's result may be an argument of the second. An induction following such a def splits on the match as ACL2 does: the first call gives a hypothesis in both cases, the second one at the state the first returns. A recursive call may not take another one as an argument, in any def (E009): `(comp l (comp r acc))`, the accumulator style, is rejected; compute the inner call in a separate def, or build the result with `append` and prove a lemma about it. Otherwise add a `Nat` measure:

```lisp
(defun range ((lo Nat) (hi Nat)) (List Nat)
  :measure (- hi lo)
  (if (>= lo hi) nil (cons lo (range (+ lo 1) hi))))
```

Each call creates an obligation that the measure decreases. **A def is admitted only once all its obligations are proven,** and they are proven without the def's own equation. An obligation that mentions the def itself, as nested recursion like `(f (f n))` would, is rejected. The checker proves each obligation by simplification (The simplifier), with the theorems proved before the def as rules. One that fails is an open obligation (`range.measure.1`, E030). When it needs a lemma, such as `(<= (len (drop-prefix x xs)) (len xs))` for a `:measure (len xs)` that recurses on `(drop-prefix h t)`, state the lemma as a `defthm` before the def (Theorems): a lemma after the def does not help, as in ACL2. The obligation sees the parameters' types, so lemmas about typed values apply.

An unadmitted def still runs, so you can test it, but proofs cannot use its equation. A theorem whose proof needs it is reported `blocked`, never `proven`. Without this rule, `(defun bad ((n Nat)) Nat :measure n (+ 1 (bad n)))` would give the equation `(= (bad n) (+ 1 (bad n)))`, from which anything follows. Defs returning `IO` are outside the logic and may loop freely.

**Mutual recursion.** Defs that call each other form a group:

```lisp
(deftype Rose (node (val Nat) (kids (List Rose))))

(mutual
  (defun rsum ((t Rose)) Nat
    (match t ((node v ks) (+ v (rsums ks)))))
  (defun rsums ((ts (List Rose))) Nat
    (match ts (nil 0) ((cons h r) (+ (rsum h) (rsums r))))))
```

Every member sees every other, and a call of any member is a recursive call: it may not take another such call as an argument (E009). The group is admitted as one, as ACL2 admits a `mutual-recursion`: each member has an argument it recurses on, which the checker finds, and every call, of any member, passes a structural part of the caller's (here `ks` of `t`, `h` and `r` of `ts`). A group that does not shrink an argument in every call has its members' measure items open (E030). Otherwise give every member a `:measure`, as ACL2's `mutual-recursion` takes one per member: at each call of a member, the called member's measure at the call's arguments must be smaller than the caller's, under the call's tests (`(mutual (defun ev ((n Nat)) Bool :measure n (if (= n 0) true (od (- n 1)))) (defun od ((n Nat)) Bool :measure n (if (= n 0) false (ev (- n 1)))))`). These obligations are proved as a def's are, and each member's items are proven when they all are. Theorems about such a group open its members, but no induction follows it yet (E016 for a group of theorems). A `:measure` on some members but not all is E001. Members take no function or interface parameters and do not return `IO`. Types nested through each other, as `Rose` and `(List Rose)`, or an `Expr` with fields of type `(List Expr)` and `(List (Bind Expr))`, have their sizes and type predicates defined together, so that a value's type says its parts' types too. Theorems about a group are proved together (Theorems, Mutual groups).

## Interfaces

An interface is a set of functions plus the properties they must satisfy, its laws. An impl supplies the functions. A law is stated with `defprop` inside the `definterface`, the only place `defprop` remains: it is a statement, not a theorem.

```lisp
(definterface (Order T)
  (le ((a T) (b T)) Bool)
  (defprop total ((a T) (b T)) (or (le a b) (le b a)))
  (defprop trans ((a T) (b T) (c T))
    (implies (and (le a b) (le b c)) (le a c))))

(defimpl NatOrder (Order Nat)
  (le ((a Nat) (b Nat)) Bool (<= a b)))
```

A parameter of interface type is a template, like a function parameter: `(defun sort ((O (Order T)) (xs (List T))) ...)` calls `(O.le x y)`, and callers pass `NatOrder`.

A theorem about `sort` is proven once, generically. In that proof `O.le` is an unknown function, and the interface's laws are its only hypotheses. A law is no rule: a proof uses it by name with `:use`, as `:hints (("Goal" :use ((:instance O.total (a x) (b y)))))`, or through a lemma proved that way (Hints). Each use at a concrete impl is then checked by replaying the proof with the impl substituted, the same way templates compile. Each impl's laws are obligations of their own (`NatOrder.trans`). The waterfall proves them, with the theorems before the impl as rules, and any that fail become open obligations.

**An interface needs a witness.** If an interface's properties contradict each other, every generic property over it is vacuously true. So each interface that a theorem quantifies over must have at least one `defimpl` with all its obligations proven. Until then, the gate reports those theorems as `vacuous-risk`. Base's `Order` has `NatOrder`.

## Properties

A property is a named Bool term that must be `true` for every value of its parameters. It is stated, and proved, as a `defthm` (Theorems). There is no separate kind of lemma: every theorem is one.

```lisp
(defthm len-append ((xs (List A)) (ys (List A)))
  (= (len (append xs ys)) (+ (len xs) (len ys))))

(defthm len-map ((f (-> A B)) (xs (List A)))
  (= (len (map f xs)) (len xs)))
```

Hypotheses are written with `(implies hyp concl)`. Every proved theorem is a rule for the theorems after it (Theorems, Rules).

There is no `exists`. State existence by writing the function that finds the witness and saying what it returns:

```lisp
(defthm index-of-found ((x Nat) (xs (List Nat)) (i Nat))
  (implies (= (index-of x xs) (some i))
           (= (nth xs i) (some x))))
```

A "for all" inside a hypothesis becomes a predicate such as `(all (fn (x) (> x 0)) xs)` from Base, or your own recursive one.

### Tests

A `deftest` is a property that is run and never proved:

```lisp
(deftest rev-example () (= (rev (list 1 2 3)) (list 3 2 1)))
(deftest rev-twice ((xs (List Nat))) (= (rev (rev xs)) xs))
```

- **Without parameters it is evaluated once.** It prints `(passed rev-example)`, or `(false rev-example :left (list 3 2 1) :right (list 1 2 3))` with the value of each side when the statement is an equation (`(false name)` otherwise). Running out of steps is an error (E018), not a pass.
- **With parameters it is tried on random values,** exactly as a `defthm` is before its proof: `(passed rev-twice :tested 2000)`, or `(false rev-twice :counterexample ((xs (list 0 1))))`.
- **A test is evidence, not proof.** It takes no `:hints` or other options, it is no rule for the theorems after it, and nothing can cite it. A passed test leaves the gate's verdict as it is; a false one opens it. Use a test to pin an example or to try a statement before proving it; when the statement should hold for every value, make it a `defthm`.

(`defprop` with a `defproof` of proof steps, the forms before ADR 0003, are gone: either is an E001 error naming `defthm`. `test/bench/to-defthm.mjs` converts a file that uses them.)

## The simplifier

The waterfall's first step, and the proof of every measure obligation, is the simplifier. **What it does**, completely. Nothing outside this list runs:

1. **Unfold definitions** by Provable Lisp's rule. A recursive def unfolds only when its `match` picks a single branch without testing a variable. So `(len (cons h t))` opens, but `(len t)` does not, and neither does `(sorted O (cons h (insert O x t)))`, whose pattern would have to test the unknown tail. A call that waits on a deeper part, as `(ordered xs)` with `ordered` matching `(cons a (cons b t))`, opens once a split decides that part (`(cdr xs)` a cons or not), wherever it occurs. A test of the def's own recursive result is no obstacle: `(encode (cons h t))` opens to `(push h (encode t))` though `push` matches on `(encode t)`. An `if` in the body is no obstacle: `(insert O x (cons h t))` opens, and step 3 splits on `(O.le x h)`. Non-recursive defs always open, unless disabled (Theories).
2. **Rewrite with the enabled rules**, left to right, each condition closed as Rules describes. Built-in facts apply too: Bool and `if` simplification, constructors injective and distinct, equalities among the hypotheses, and arithmetic normalized. Each hypothesis is rewritten with all the others, as in ACL2, whatever their order: in `(implies (and (<= (ht (node a b)) n) (< (ht a) (ht b))) ..)` the `if` that `ht` opens to in the first is decided by the second. A rule that only permutes its arguments, such as commutativity, fires only when the result is smaller in a fixed term order. When rewriting does not end, the proof stops and reports `:looped` with the rules that cycled.
3. **Split** on each remaining `if` and `match`, including an `if` inside an arithmetic hypothesis. An `if` that blocks a call, as in `(len (if c xs ys))`, is first lifted out of it: `(if c (len xs) (len ys))`.
4. **Decide** each case by propositional logic, equality and linear arithmetic over `Nat` and `Int`, using every hypothesis, whatever the goal. Contradictory hypotheses such as `(= (+ 1 (len t)) 0)` close the case, and an integer `(not (= a b))` is split into `(< a b)` and `(> a b)`. Two calls of one function are equal when their arguments differ only in numbers the arithmetic shows equal: with `(< n 1)`, `(take (- m n) l)` is `(take m l)`. `Nat` subtraction becomes `(if (>= a b) (- a b) 0)` over `Int` first, so obligations like `:measure (- hi lo)` go through.

It never invents a lemma and treats `(* x y)` as an opaque term unless one side is a constant; induction, generalization and the rest are the waterfall's (What the waterfall does). Every run leaves a certificate that the kernel replays, so automation is never trusted.

## Theorems

`defthm` replaced `defprop` and `defproof` (`docs/adr/0003-committed-waterfall.md`). This section describes it as implemented: global rules, theories, hints on goals, and a waterfall that simplifies, inducts and pushes. Names follow ACL2, and each difference from ACL2 known so far is listed where it applies.

A theorem is stated and proved in one form. It has no proof steps:

```lisp
(defun rev ((xs (List A))) (List A)
  (match xs (nil nil) ((cons h t) (append (rev t) (list h)))))

(defthm append-nil ((xs (List A))) (= (append xs nil) xs))
(defthm append-assoc ((xs (List A)) (ys (List A)) (zs (List A)))
  (= (append (append xs ys) zs) (append xs (append ys zs))))
(defthm rev-append ((xs (List A)) (ys (List A)))
  (= (rev (append xs ys)) (append (rev ys) (rev xs))))
(defthm rev-rev ((xs (List A))) (= (rev (rev xs)) xs))
```

```lisp
(gate main.provable
  (proven append-nil)
  (proven append-assoc)
  (proven rev-append :uses (append-nil append-assoc))
  (proven rev-rev :uses (rev-append))
  PROVEN)
```

- **The form** is `(defthm name ((param Type) ...) body option ...)`. The parameters and body are a property's, with `implies` for hypotheses, so a theorem is tested before it is proved: a false one is `(false name :counterexample ...)`.
- **Nothing is cited.** `rev-rev` used `rev-append` as a rule, and `rev-append` used `append-assoc`. Theorems are proved in file order, and each sees the rules of the theorems before it. Moved to the top, `rev-rev` still proves: without `rev-append` the waterfall generalizes, as ACL2 does (What the waterfall does). But `(defthm rev-append-nil ((xs (List A)) (ys (List A))) (= (append (rev xs) (append ys nil)) (append (rev xs) ys)))` above `append-nil` is stuck, and below it is proved by simplification.
- **The gate** prints `(proven name)` and the other statuses (Project and Gate). `:uses` lists the theorems given by a `:use` hint, then those whose rules the proof used, oldest first.
- **A failure** prints the theorem's key checkpoints, as ACL2 does: `(checkpoint name :goal-name "Goal" ...)` for the goal the first simplification left, then one for each clause that failed under the induction (`:goal-name "Subgoal *1/1'"`), with the fields described under Feedback: `:where`, `:hyps` (now with the induction hypothesis), `:goal`, `:blocked`, `:near-misses` (every enabled rule whose condition failed there, up to 8), `:counterexample`, `:suggest`. A theorem that runs out of steps (a rewriting loop, or a search too long for the budget of 110,000 steps, shared by the whole proof) prints one checkpoint at the goal where the steps ran out, `(checkpoint name :goal-name "Subgoal *1/3" :steps 110000 ...)`, with `:looped` and `:rewrites` for a loop, as under Feedback, or else `:opened` (the defs that opened most) and `:splits`. The item is then `(open name :code E021)`.
- **`--only` proves the theorems before a `defthm` too.** A `defthm` cites nothing, so `--only rev-rev` first tests and proves every property before `rev-rev` in the file, as the full check does, without printing them, and `rev-rev` has their rules. The items after it are not checked. It takes as long as checking the file up to that item.
- **`provable ask` proves the file's theorems first**, silently, as `--only` does. `(simp term)` then uses their rules and the theory at the end of the file, and its `:rules` lists the theorems it used after the defs it opened. `(rules f)` lists a theorem as `(defthm name)`.

| Option | Meaning |
| --- | --- |
| `:hints (("Goal" hint ...))` | Advice for the proof (Hints below). |
| `:rule-classes :rewrite` | The default. `(:rewrite)` is the same. |
| `:rule-classes :linear` | A fact for the arithmetic instead of a rewrite rule (Rules). `(:rewrite :linear)` gives both. |
| `:rule-classes nil` | Proved, but no rule. |
| `:otf-flg t` | Push the clauses the first simplification leaves (`*1`, `*2` ..) and prove each by its own induction, instead of abandoning them to induct on the original goal (What the waterfall does, step 3). |

A misspelt option, hint or rule class, such as `:rule-classes :forward-chaining`, is an E020 error naming it. That theorem is then `(open name :code E020)` and is no rule, and the rest of the file is checked. A theorem that uses it with `:use` is `(blocked name :waits-on (it))`.

### Rules

Every proved `defthm` is a `:rewrite` rule for the theorems after it, unless it has `:rule-classes nil` (no rule) or `:rule-classes :linear` (a fact for the arithmetic, below).

- **The conclusion's form decides the rule.** `(= l r)` rewrites `l` to `r`. `(= x r)`, with `x` a variable or a value (a constant such as `zero`, `5` or `(list 1 2)`), rewrites `r` to `x`, so `(= zero (add zero zero))` rewrites `(add zero zero)` to `zero`. (A rule cannot rewrite a constant: it would apply to every occurrence of it, and loop. ACL2 refuses such a theorem; here it is turned around.) `(not P)` rewrites `P` to `false`, as `(= P false)` does. Any other conclusion `P` rewrites `P` to `true` in the goal, including in an `if` test.
- **Hypotheses are conditions,** relieved by proving them: a condition is simplified by definitions, the built-in facts and the other enabled rules, then checked against the goal's hypotheses with propositional logic, equality and linear arithmetic. Using rules there is *backchaining*, as in ACL2: with `(defthm big-ok ((n Nat)) (implies (big n) (ok n)))` and `(defthm ok-pos ((n Nat)) (implies (ok n) (pos n)))`, `ok-pos` proves `(pos n)` from a hypothesis `(big n)`, `big-ok` relieving its condition. Two guards keep it finite: rules relieve conditions only two deep (a rule's condition, and a condition of the rule that relieves it), and a condition with the head of one being relieved and not smaller than it fails at once (ACL2's ancestors check), so `(implies (allz (cons 0 x)) (allz x))` does not try `(allz (cons 0 (cons 0 y)))` for `(allz (cons 0 y))`. The condition that a variable has its declared type (`xs` is a `(List Nat)`) is relieved by the type lemmas alone. A condition not relieved is listed with its rule in `:near-misses`.
- **A variable only a hypothesis mentions is bound from the goal's hypotheses** (ACL2's free-variable matching). In `(defthm all-lt-not-mem ((xs (List Nat)) (b Nat) (x Nat)) (implies (and (all-lt xs b) (>= x b)) (= (mem x xs) false)))`, the left side `(mem x xs)` does not bind `b`. Where the rule matches, the first hypothesis that mentions `b`, `(all-lt xs b)`, is matched against the goal's hypotheses (and the facts the simplifier has added to them), and each one that matches gives a value: with `(all-lt xs 5)` among them, `b` is `5`, and the other hypotheses, here `(>= x 5)`, are relieved as usual. The first value whose hypotheses are all relieved wins; if none is, the rule does not fire. So `(implies (all-lt xs 5) (= (mem (+ x 5) xs) false))` is proved by the rule. A transitivity rule such as `(implies (and (keys-gt m k) (<= b k)) (keys-gt m b))` works the same way: `k` is found from a hypothesis `(keys-gt m 7)`. The type of such a variable does not bind it: only a hypothesis of the theorem's own does.
- **Every other variable must occur in the left side,** or in the conclusion if the rule is not an equation. A variable that neither the left side nor a hypothesis mentions, such as one only in the right side (`(= (len (cons y xs)) (len (cons z xs)))`, `z`), has no value: the theorem is proved but is no rule, and warning W003 names it, `:vars (z)`; give the instance with `:use` (Hints). A conclusion `(= x y)` between two variables, as in `(implies (= (rev a) (rev b)) (= a b))`, is no rule either, since it would rewrite a variable (ACL2 refuses it too), and W003 names both: `:vars (a b)`. A conclusion between two values, or a value alone, is no rule either, with W003.
- **Order.** At each term the rules are tried before the term's def opens, newest first: the theorem proved last is tried first, as in ACL2. The same order lists `:near-misses`.
- **An inequality is also a fact for the arithmetic.** A rule whose conclusion is an inequality, `(<= (len xs) (len (app xs ys)))`, proves that term true where it occurs, and the linear arithmetic also uses its instance at a term of the goal that matches one of its sides, when that side mentions every variable and the conditions are facts (or, when the case is otherwise stuck, proved without rules).
- **`:rule-classes :linear`** (ACL2's) makes a theorem whose conclusion is an inequality, or an equation (two inequalities), a fact for the arithmetic only: it rewrites nothing. Wherever a term the arithmetic sees matches a term of the conclusion that mentions every variable (its trigger, also inside a sum), the instance is a fact, its conditions relieved by the facts and, for an inequality, by the arithmetic over the facts (without rules: no chaining). So bounds can be stated as they are, as the store's heights of a rotation:

  ```lisp
  (deftype Tree tip (bin (l Tree) (r Tree)))
  (defun ht ((t Tree)) Nat
    (match t (tip 0) ((bin l r) (+ 1 (if (< (ht l) (ht r)) (ht r) (ht l))))))
  (defun rotl ((l Tree) (r Tree)) Tree
    (match r (tip (bin l r)) ((bin rl rr) (bin (bin l rl) rr))))
  (defthm ht-rotl-lo ((l Tree) (r Tree))
    (implies (< (+ 1 (ht l)) (ht r)) (<= (ht r) (+ 1 (ht (rotl l r)))))
    :rule-classes :linear)
  (defthm ht-rotl-hi ((l Tree) (r Tree))
    (implies (< (+ 1 (ht l)) (ht r)) (<= (ht (rotl l r)) (+ 1 (ht r))))
    :rule-classes :linear)
  (in-theory (disable rotl))
  (defthm ht-node-rotl ((l Tree) (r Tree) (x Tree))
    (implies (and (< (+ 2 (ht l)) (ht r)) (= x (rotl l r)))
             (and (< (ht r) (+ 2 (ht x))) (< (ht x) (+ 2 (ht r))))))
  ```

  `ht-node-rotl` is `(proven ht-node-rotl :uses (ht-rotl-lo ht-rotl-hi))`: the trigger `(ht (rotl l r))` is inside the sum `(+ 1 ..)`, and the condition `(< (+ 1 (ht l)) (ht r))` follows from the hypothesis. As `:rewrite` rules they are not used there, and it is stuck. A theorem whose conclusion is no inequality or equation, or none of whose terms mentions every variable, is no `:linear` rule, with warning W003. (ACL2 triggers on the maximal terms only, relieves conditions by rewriting, and makes no arithmetic fact of a `:rewrite` rule.)
- **Permutative rules** are rules whose two sides are the same up to renaming variables, such as commutativity. One applies only when its result is smaller in a fixed total order on terms (ACL2's loop-stopper), so it rewrites one way and never back:

  ```lisp
  (defun mx ((a Nat) (b Nat)) Nat
    :measure a
    (if (= a 0) b (if (= b 0) a (+ 1 (mx (- a 1) (- b 1))))))
  (defthm mx-comm ((a Nat) (b Nat)) (= (mx a b) (mx b a)))
  (defthm mx-swap ((f (-> Nat Nat)) (a Nat) (b Nat))
    (= (f (mx b a)) (f (mx a b))))
  ```

  `mx-swap` is proved by simplification: `mx-comm` rewrites one side into the other.
- **A rule whose right side contains an instance of its left side loops.** `(defthm len-rev ((xs (List A))) (= (len xs) (len (rev xs))))` is proved, but as a rule it rewrites `(len xs)` into a bigger `len` term. The next theorem that mentions `len` is stuck with `:looped (len-rev)`, and its `:rewrites` show the growing term, cut off below depth 6 with `...`. (ACL2 loops on it too.) Turn the equation round. If the theorem must keep this form, give it `:rule-classes nil` and use instances where they are needed:

  ```lisp
  (defthm len-rev ((xs (List A)))
    (= (len xs) (len (rev xs)))
    :rule-classes nil)
  (defthm len-rev-rev ((xs (List A)))
    (= (len (rev (rev xs))) (len xs))
    :hints (("Goal" :use (len-rev (:instance len-rev (xs (rev xs)))))))
  ```

- **W002: a rule about a non-recursive def.** The rules at a term are tried before its arguments are simplified, so a rule whose left side calls a non-recursive def below its head fires on a term written with that call: `(len (rot (rev y)))` with `len-rot` of `(= (len (rot x)) (len x))`. But where rewriting an argument produces the call, the def has opened before the enclosing term is tried, and the rule does not fire: with `(defun rot2 ((x (List A))) (List A) (rot x))`, `len-rot` never sees `(len (rot y))` in `(len (rot2 y))`. (ACL2 rewrites the arguments first, so there such a rule does not fire on the term as written either.) Such a rule gets ACL2's warning:

  ```lisp
  (defun max2 ((a Nat) (b Nat)) Nat (if (<= a b) b a))
  (defthm max2-assoc ((a Nat) (b Nat) (c Nat))
    (= (max2 (max2 a b) c) (max2 a (max2 b c))))
  ```

  ```lisp
  (warning max2-assoc
    :code W002
    "the rule's left side calls the non-recursive def max2, which opens before the rule can match a call that rewriting produces (a call written in the goal still matches); disable max2 once its lemmas are proved"
    :defs (max2))
  ```

  This is by design, and ACL2's behaviour too: an enabled def is its body, so the theorems after it see the body, not the call. The usual pattern is ACL2's: prove the lemmas about a def while it is enabled (their proofs open it), then disable it with `(in-theory (disable max2))`, so that the theorems after it use the def only through its lemmas. Until it is disabled, a later theorem opens the def where its rule would have applied, and may be stuck, or run out of steps with the def among `:opened`: in the store trial, `to-list-bal` ran out of steps until `node`, `rot-r`, `rot-l` and `bal` were each disabled after their lemmas. A def at the head, as in `(= (max2 a b) (max2 b a))`, gets no warning, since the rules at a term are tried before its def opens. ACL2 warns there too.

### Theories

The event `(in-theory (disable name ...))` disables names for the theorems after it in the file. `(in-theory (enable name ...))` enables them again. A name is a theorem, meaning its rule, or a def, meaning its unfolding.

- **A disabled theorem** is no rule.
- **A disabled def** does not open, whether it is recursive or not, except on constant arguments, which are still evaluated. It stays closed under a recursive call too: with `(defun dbl ((xs (List Nat))) (List Nat) (app xs xs))` disabled, `(= (len (dbl xs)) (* 2 (len xs)))` is stuck at `(len (dbl xs))` and wants a rule about `(len (dbl xs))` or `dbl` enabled. That evaluation is ACL2's executable counterpart, which `(disable f)` leaves enabled.
- **A disabled def keeps its type lemma.** Every def returning a datatype or a number has one, proved from its definition (ACL2's `:type-prescription` rule), and it relieves a rule's type conditions about the def's calls. With `(defun dbl ((xs (List Nat))) (List Nat) (append xs xs))` disabled, a rule about `(len (dbl xs))` rewrites `(len (dbl (dbl xs)))`: its condition that `(dbl xs)` is a `(List Nat)` holds by `dbl`'s type lemma. The type lemma also decides a call's constructor: when the facts exclude all constructors of its type but a nullary one, the call is that one, so `(not (= (find k m) none))` contradicts a case where `(find k m)`, a `(Maybe Nat)`, is not a `some`; when they exclude all of them, the case is impossible. A def with function parameters has a type lemma at each call with known functions: `(map (fn (x) (+ x 1)) xs)` is a `(List Nat)` when `xs` is, although `map`'s own lemma says only that it returns a list, since its `f` could return anything. A lambda in a theorem may capture the theorem's variables; the lemma then assumes their types.
- **The hint `:in-theory`** takes the same two forms and changes the theory for one proof only.
- **Other theory expressions** (`(current-theory ..)`, `deftheory` and the rest) are E020 errors. So is a name that is not a theorem or def defined before that point.

```lisp
(defun max2 ((a Nat) (b Nat)) Nat (if (<= a b) b a))
(defthm max2-comm ((a Nat) (b Nat)) (= (max2 a b) (max2 b a)))
(defthm max2-assoc ((a Nat) (b Nat) (c Nat))
  (= (max2 (max2 a b) c) (max2 a (max2 b c))))
(in-theory (disable max2))

(defthm max2-ge ((a Nat) (b Nat)) (<= a (max2 a b)))
(defthm max2-ge-2 ((a Nat) (b Nat)) (<= a (max2 a b))
  :hints (("Goal" :in-theory (enable max2))))
(defthm max2-3 () (= (max2 3 5) 5))
(defthm f-max2 ((f (-> Nat Nat)) (a Nat) (b Nat) (c Nat))
  (= (f (max2 a (max2 c b))) (f (max2 (max2 a b) c))))
```

- `max2-ge` is stuck at `(not (< (max2 a b) a))`, because `max2` stays closed.
- `max2-ge-2` and `max2-3` are proved.
- `f-max2` is proved by `max2-assoc` and `max2-comm`, without opening `max2`.
- The order matters, because the newest rule is tried first, as in ACL2. With `max2-comm` proved after `max2-assoc`, it rewrites `(max2 (max2 a b) c)` to `(max2 c (max2 a b))` before `max2-assoc` is tried, and `f-max2` is stuck. (ACL2 warns there that `max2-comm` subsumes `max2-assoc`, and proves `f-max2` in either order.)

### Hints

Hints go on the goal named `"Goal"`, which is the theorem itself. The name ignores case.

| Hint | Meaning |
| --- | --- |
| `:induct (f a ...)` | Induct at once, without simplifying first, by `f`'s scheme: one case per branch of `f`, with the induction hypotheses at its recursive calls. `f` must be recursive (E020). |
| `:induct x` | Induct at once on the variable's type. |
| `:induct t` | Induct at once, by the waterfall's own best candidate (step 3 below), skipping the first simplification, as ACL2's `:induct t`. |
| `:use (item ...)` | Each item is a theorem name, or `(:instance name (var term) ...)`; a law of an interface parameter counts as a theorem, by its name (`(:instance O.total (a x) (b y))`). Each becomes a hypothesis of the goal. A variable left unbound is this theorem's variable of the same name. Binding a name that is not a variable of the used theorem is E020. Theorems with `:rule-classes nil` can be used. |
| `:in-theory (enable ...)`, `(disable ...)` | The theory for this proof (Theories). |

`:do-not-induct t` stops after the first simplification: no induction is tried. `:cases (t ...)` splits every case of the proof on each term (a term of a datatype splits by its constructors, a Bool term into true and false). `:do-not (p ...)` names processes not to use: `induct` is `:do-not-induct t`; on `"Goal"`, `fertilize`, `generalize` and `eliminate-irrelevance` rule those steps out everywhere in the proof (What the waterfall does, step 4); `preprocess`, `simplify` and `eliminate-destructors` are accepted and have no effect yet, nor has `:do-not` on a subgoal other than for `induct`; any other name is E020.

Hints may also be given on an induction case of the induction on the original goal, `"Subgoal *1/k"`, with the names `PROVABLE_WF_DEBUG=1` prints (the cases are numbered n down to 1 in the def's order, as ACL2 does). There `:use`, `:cases`, `:in-theory`, `:do-not-induct` and `:do-not` apply while that case, and what is pushed from it, is proved. Their terms are written over the theorem's variables, and in the case they stand for the case's values: in the step case of an induction on `xs`, `xs` is the case's list. They may also name the case's variables, the names its checkpoint prints in `:where` for the parts of the values the induction takes apart: where a checkpoint says `:where ((xs (cons h t)))`, `t` is the rest of the case's list, so `("Subgoal *1/1" :use ((:instance len-rev (xs t))))` uses `len-rev` at it. The names are those of the followed def's pattern (`(cons h t)` for a def that matches on `xs`), else the constructor's fields (`(cons head tail)` for `drop`, which tests `n` before it matches), a name the theorem uses getting a number (`tail2`); a record in a field is named by its parts, `(cons (entry k val) rest)`. A name that is neither the theorem's variable nor the case's is E020, which lists both. A hint on a goal the proof never reaches is warning W004. `:expand (call ...)` opens each call named wherever it occurs, whatever Provable Lisp's unfolding rule or the theory says (as ACL2's `:expand`): with `ln` disabled, `:expand ((ln (cons x xs)))` proves `(= (ln (cons x xs)) (+ 1 (ln xs)))`; on a case, `("Subgoal *1/1" :expand ((ln xs)))` opens the case's `(ln (cons h t))`. `:induct` on a case, and hints on other goal names (`"Subgoal *1/2'"`, `"Subgoal *1.1/1"`), parse but are not implemented yet: the gate leaves the theorem open with E016 (`the hint :induct on "Subgoal *1/2" is not implemented yet`) and checks the rest of the file.

### Mutual groups

Theorems about the defs of a mutual group are proved together, as a group of their own:

```lisp
(mutual
  (defun dbl ((t Rose)) Rose
    (match t ((node v ks) (node (* 2 v) (dbls ks)))))
  (defun dbls ((ts (List Rose))) (List Rose)
    (match ts (nil nil) ((cons h r) (cons (dbl h) (dbls r))))))

(mutual
  (defthm rsum-dbl ((t Rose)) (= (rsum (dbl t)) (* 2 (rsum t))))
  (defthm rsums-dbls ((ts (List Rose))) (= (rsums (dbls ts)) (* 2 (rsums ts)))))
```

```lisp
(gate main.provable (proven rsum-dbl) (proven rsums-dbls) PROVEN)
```

Each theorem is about a call of one of the group's defs with a variable where that def recurses, here `(dbl t)` and `(dbls ts)`. One induction follows the whole group, as ACL2's flag induction (`make-flag`, `defthm-flag`, `defret-mutual`): the cases of `rsum-dbl` are those of `dbl`'s definition, and each call of a def of the group in a case gives the hypothesis of the theorem about that def at the call's argument, so `rsum-dbl`'s case has `rsums-dbls` at `ks`. The cases of all the theorems are numbered as one induction's (`Subgoal *1/4` .. `*1/1` here, those of `dbl` first; `PROVABLE_WF_DEBUG=1` prints them).

- **The call.** When a theorem calls defs of several groups, the group every theorem calls is followed, the calls in the conclusion first; `:induct (f x ..)` on a theorem's `"Goal"` names its call.
- **Hints.** A theorem's other hints on `"Goal"` (`:in-theory`, `:expand`, `:use`, `:cases`, `:do-not`, `:do-not-induct`) are in force while its own cases are proved. Its hints on `"Subgoal *1/k"` apply to that case when it is one of its own, with the case's variables as a single theorem's (`PROVABLE_WF_DEBUG=1` prints which theorem's case each is); on another theorem's case they are W004. Other goal names are E016, as for one theorem.
- **Advice.** `provable advise FILE NAME` works on a theorem of a group: each trial proves the whole group, a lemma going before the `(mutual ..)` form.
- **Rules.** Each theorem is a rule afterwards, as any `defthm`. None is a rule for the others while the group is proved.
- **Failure.** Every theorem of the group is open, and the checkpoints are those of the theorem whose case failed, by its goal name.
- **Changing arguments.** An argument the group's calls change, as an environment a compiler pass extends (`(comp (cons x env) b)`), is generalized, as ACL2's flag induction substitutes all of a call's arguments: each call's hypothesis is the theorem at the call's arguments, here at `(cons x env)`. An argument passed on unchanged (a parameter of the caller) stays the same in the hypotheses.

### What the waterfall does

A theorem goes through these steps, in order, and nothing outside this list runs:

1. **Test.** A counterexample stops it with `false`.
2. **Simplify** the whole goal: the simplifier's four steps (The simplifier), with the enabled rules and the theory. If every case closes, the theorem is proved.
3. **Induct on the original goal**, not on the cases simplification left. Each call of a recursive def whose measured argument is a variable suggests a scheme, and so does a parameter's type. Each candidate is scored by the share of its arguments that are variables the recursion changes. Candidates that change a common variable to the same term, and agree on every variable both change, are merged into one scheme with all their substitutions (only defs with one recursive call merge). A candidate that changes a variable another call holds fixed is flawed, and comes after the rest. **Only the best-scored candidate is tried.** In `(= (take n (zip xs ys)) (zip (take n xs) (take n ys)))`, the calls of `zip` and `take` merge into one scheme, which changes `n`, `xs` and `ys` together, and it proves the theorem. ACL2 also inducts on the original goal once it has split the goal and pushed a subgoal, unless `:otf-flg t` is given. With `:otf-flg t` Provable Lisp does the same as ACL2: each clause the first simplification leaves is pushed (as `*1`, `*2` ..) and proved by its own induction, and the original goal is not inducted on. `(= (butlast (append xs ys)) (butlast-concat xs ys))`, which splits on `(null ys)`, proves either way: with `:otf-flg t` as `*1` and `*2`, without it by the induction on the original.
4. **Each induction case is simplified.** A case that simplification cannot close is **pushed**:
   - Its clause (the case's hypotheses and goal) is cleaned. Literals that add nothing are dropped: `true`, exact repeats, conjunctions of other literals, and facts about a variable that occurs nowhere else.
   - **Destructors are eliminated.** A variable `x` that the clause knows is a cons (a hypothesis `(consp x)`, as in the case `(cons h t)` of a match), and whose `(car x)` or `(cdr x)` occurs, becomes `(cons a d)` throughout, with `a` and `d` fresh variables; its type hypothesis gives them their types (for a `(List Nat)`, `a` is a `Nat` and `d` a `(List Nat)`). A part that is itself known to be a cons is taken apart the same way. Nothing is lost: the clause about `a` and `d` is equivalent to the one about `x`. A `(car e)` or `(cdr e)` of anything else stays as it is.
   - The clause is then simplified on its own (step 2). If that does not prove it, a hypothesis `(= x y)` between two variables is used to replace `x` by `y` throughout (nothing is lost), and the steps below may replace the clause by one that implies it. They can lose provability (the new clause may be false where the old one is true), so the tester checks each new clause first, and a step whose clause it falsifies is not taken (`PROVABLE_WF_DEBUG=1` shows it as `(miss generalize :clause .. :counterexample ..)`). `:hints (("Goal" :do-not '(fertilize generalize)))` rules them out.
   - **Fertilize:** an equality hypothesis, such as the induction hypothesis, is used up. If one side of `(= l r)`, say `r`, occurs in the goal and `l` does not, `r` is replaced by `l` in the goal (only in its right side, when the goal is an equation with `r` on both sides) and the hypothesis is dropped. In `rev-rev`, the case `(= (rev (append (rev d) (list a))) (cons a d))` under `(= (rev (rev d)) d)` becomes `(= (rev (append (rev d) (list a))) (cons a (rev (rev d))))`, as in ACL2. Simplification has already rewritten with the hypothesis, so `r` may be what it rewrote `l` to; when putting `l` back leaves no term for generalization to share, the hypothesis is only dropped (in `rev-append`'s case, `(= (append (append (rev ys) (rev t)) (list h)) (append (rev ys) (append (rev t) (list h))))` loses `(= (rev (append t ys)) (append (rev ys) (rev t)))`).
   - **Generalize:** a call common to both sides of the goal, or to a hypothesis and the goal, becomes a fresh variable, with the type of the call's result as a hypothesis (the largest such calls, all at once). `rev-rev`'s case becomes `(= (rev (append rv (list a))) (cons a (rev rv)))` with `rv` a `(List A)`, which is proved by induction on `rv`. The case is that clause's instance at `rv := (rev d)`.
   - **Eliminate irrelevance:** hypotheses that share no variable with the goal, nor with the hypotheses that do, are dropped (a type hypothesis links no variables: it stays when its variable does). `rev-rev`'s generalized case loses `d`'s type, as ACL2's does. An unrelated hypothesis kept in a pushed clause can win its induction with calls on its own variables.
   - The clause is then proved by step 3, on its own. A pushed clause may push once more, two levels in all. In `(implies (>= n (len xs)) (= (take n xs) xs))`, the case `(= n 0)` is `(= nil xs)` under `(<= (len xs) 0)`, which is pushed and proved by an induction of its own.
   - If a pushed clause is not proved, the theorem fails. No other candidate is tried.
5. **On failure,** the gate prints the key checkpoints: the goal step 2 left, and the cases of step 4 that failed, by their goal names.

A rewriting loop is reported with `:looped`, as under Feedback. `PROVABLE_WF_DEBUG=1` prints on stderr the candidates with their scores, the goal names as ACL2 prints them (`*1 (the initial Goal) is pushed for proof by induction`, `Subgoal *1/2`, `*1.1 (Subgoal *1/1') is pushed for proof by induction`; ACL2 counts simplification steps in primes, `Subgoal *1/1'5'`, where Provable Lisp gives the simplified clause one prime), each pushed clause in the kernel's syntax, and which step proved each theorem. Its format is not fixed.

So `rev-rev`, `(= (len (rev xs)) (len xs))`, `(= (count n (rev xs)) (count n xs))` and the like prove with no lemma, as in ACL2 (`test/bench/generalize/`).

**Not in the waterfall yet** (planned, as in ACL2): hints on pushed goals.

### Advice: `provable advise`

The waterfall commits to one route and never searches. When a theorem fails, `provable advise FILE NAME` searches for you, outside the checked semantics. It runs the same pipeline as `:suggest` (Feedback), with the full steps on and a larger budget, and prints the first edit that works. A proof never depends on the advisor. An edit it prints is ordinary source: once it is in the file, the file proves without the advisor.

```lisp
(advise rv-ln
  (lemma
    (defthm ln-app
      ((xs (List A)) (x A))
      (= (ln (app xs (cons x nil))) (+ 1 (ln xs))))
    :checked (proves makes-theorem-prove)))
```

That is the advice for `rv-ln`, `(= (ln (rv xs)) (ln xs))`, when there is no lemma about `(ln (app xs ys))` and the theorem has `:hints (("Goal" :do-not '(fertilize generalize)))` (without that hint the waterfall fertilizes and generalizes the same way itself, and proves it). Its step case is stuck at `(= (ln (app (rv t) (cons h nil))) (+ 1 (ln t)))` under the induction hypothesis `(= (ln (rv t)) (ln t))`. To apply the edit, put the `defthm` before the theorem.

How it works:

1. It checks the file up to the theorem, as `provable check` does.
2. It takes the candidates of the theorem's checkpoints (Feedback, `:suggest`): lemmas, then hints.
3. It tries each one, as `--suggest full` does: the lemma is proved, then the theorem is proved with it. Each try is a trial on the checker, which is put back after it.
4. It prints the best lemma that proves and makes the theorem prove, after mm0-c accepts the edited file up to the theorem.
5. A lemma that proves and clears its checkpoint, but leaves the theorem open, is kept. The checkpoints of the next check give a second lemma. The edit is then `(lemmas (defthm ...) (defthm ...) :checked ...)`. In IsaPlanner's `(= (rev (filter p xs)) (filter p (rev xs)))`, the first lemma covers the step case where `(p h)` holds, and the second the case where it does not.
6. A hint that makes the theorem prove, and that mm0-c accepts, is printed after the lemma, as `(hint ("Goal" :induct (rva xs ys)) :checked (makes-theorem-prove))`. It goes in the theorem's own `:hints`, as for `:suggest`.

The hints it tries, besides those of the checkpoints:

- **Other inductions,** as `:induct` on `"Goal"`: the waterfall's next-scored induction candidates (step 3 of What the waterfall does; it tries only the best), then each candidate's call with an argument that is no variable replaced by a variable of that argument, an accumulator generalized, then the calls merged into a candidate, each alone.
- **Disabling a rule,** as `:in-theory (disable r)` on `"Goal"`: a rule in `:looped`, a near-miss's rule, a def in `:opened`.
- **`:use` of an earlier theorem** whose rule did not fire, on the checkpoint's goal: a near-miss's rule, its variables bound by matching, or a theorem whose conclusion matches the checkpoint's goal, such as one that is no rule (W003).

The budget: at most 12 lemmas and 12 hints, each proof within the waterfall's 110,000 steps, and 3,000,000 steps in all. `--budget N` sets how many lemmas are tried. The same file always gets the same advice.

```lisp
(advise rva-ln
  (lemma
    (defthm ln-rva
      ((xs (List A)) (ys (List A)))
      (= (ln (rva xs ys)) (+ (ln xs) (ln ys))))
    :checked (proves makes-theorem-prove))
  (hint ("Goal" :induct (rva xs ys)) :checked (makes-theorem-prove)))
```

That is for `(= (ln (rva xs (app ys zs))) (+ (ln xs) (ln (app ys zs))))`, which the waterfall inducts on by `(ln xs)` and fails. Either edit alone proves it. A rule pair that loops gets `(hint ("Goal" :in-theory (disable f-g)) :checked (makes-theorem-prove))`.

If nothing works, the advisor prints `(advise NAME :tried N)`, where N is how many trials ran. A theorem that proves prints `(advise NAME :proven)`, and one with a counterexample prints its `false` line and `(advise NAME :false)`. `--candidates` prints the lemma candidates without trying them, with the checkpoint each came from and the step that made it: `(candidates NAME (lemma (defthm ...) :from "Subgoal *1/1'" :by generalize) ...)`. `PROVABLE_SUGGEST_DEBUG=1` prints each test and trial on stderr.

`:expand` is not proposed.

## Feedback

The checker explains itself, so this guide doesn't have to. Read its output closely: it usually contains the next step.

### Checkpoints

When the waterfall cannot prove a theorem, it prints its key checkpoints (Theorems): each a goal that fails on its own, after simplification. With `app`, `rv` and `ln` as under Advice and `:hints (("Goal" :do-not '(fertilize generalize)))`, `rv-ln` prints, after the checkpoint at `"Goal"`:

```lisp
(checkpoint rv-ln
  :goal-name "Subgoal *1/1'"
  :where ((xs (cons h t)))
  :hyps ((= (ln (rv t)) (ln t)))
  :goal (= (ln (app (rv t) (cons h nil))) (+ 1 (ln t)))
  :blocked (((ln (app (rv t) (cons h nil))) :waits-on (app (rv t) (cons h nil)) :because (variable t))
             ((rv t) :waits-on t :because (variable t))
             ((ln t) :waits-on t :because (variable t)))
  :near-misses ()
  :counterexample (none :tested 2000)
  :suggest ((lemma
              (defthm ln-app
                ((xs (List A)) (x A))
                (= (ln (app xs (cons x nil))) (+ 1 (ln xs))))
              :tested 2000)
             ...))
```

- **The case** is one the rules so far don't close. Cases that the induction hypothesis or a rule closes are left out, so this is where to work.
- **Terms** are printed in Provable Lisp, each value in its type's own constructors (`(succ n)`, `(some x)`, `(plus a b)`), never in the logic's encoding of them.
- **`:where`** gives each value the case has taken apart as a pattern, with names for its fields, nested for records in a list: `((rs (cons (run count item) tail)))`. The hypotheses and goal use those names, so any term in them is valid Provable Lisp in that case. The names are the fields' own names unless the followed def's pattern names them. The constructor tests this implies, and `Nat` facts such as `(>= x 0)`, are left out.
- **`:hyps`** are the case's hypotheses, the induction hypothesis among them.
- **`:blocked`** names each call that could not unfold, and why. When the goal is `false` (the hypotheses should contradict), these are the hypotheses' calls.
- **`:near-misses`** lists rules whose left side matched a term but whose condition failed, with the condition that failed. This is the usual sign that a hypothesis or lemma is missing.
- **When a proof runs out of steps**, the checkpoint says where they went instead: `:opened` names the defs opened most, with counts, and `:splits` the case splits made. A def opened hundreds of times, such as `(ht 348)`, usually wants a lemma about it at the shape the goal builds (the height of a rotated node). Rules that rewrite in a cycle are reported as `:looped` with `:rewrites`, what each last rewrote and to what.
- **`:counterexample`** is a search on the case with its hypotheses. Finding one means this route fails, though the theorem may still be true. Typically the induction hypothesis is too weak and a more general lemma is needed.
- **`:suggest`** lists fixes to try, each in the exact form to add to the file. It follows ACL2's Method: the key checkpoint is the next lemma to prove. See Suggestions below.
  - Proving a suggestion is still your job, or `provable advise`'s (Theorems, Advice). The editor's panel has buttons that make these edits (README).
  - **`:suggest ()`** means there is nothing to suggest. At `"Goal"`, `:see ("Subgoal *1/1'")` then names the induction's checkpoints, where to look next.

#### Suggestions

Every check runs the fast steps. They print lemmas only, each tested:

```lisp
(lemma (defthm add-succ-right ((a MyNat) (b MyNat))
         (= (add a (succ b)) (succ (add a b))))
       :tested 2000)
```

1. **The goal is the lemma.** A checkpoint of an induction case is a lemma candidate: its goal alone, else its goal under the fewest of its hypotheses it needs. The top-level goal is not one: it is the theorem itself.
2. **Generalized.** Then come these candidates:
   - the goal cross-fertilized with an equality hypothesis (the induction hypothesis, one side put for the other);
   - each subterm that occurs twice or more, or the stuck call, replaced by a variable;
   - the case folded back: a side of the goal over the parts of a value the case took apart, when a call on the whole value equals it, becomes that call, and the value a variable. In a case `(plus a b)` with goal `(= (tm-big-step (tm-small-step (plus a b))) (+ (tm-big-step a) (tm-big-step b)))`, the right side is `(tm-big-step (plus a b))`, so the lemma is `(= (tm-big-step (tm-small-step s)) (tm-big-step s))`;
   - a comparison among the hypotheses that the others refute;
   - the conditions of near-misses, one step of a call blocked on an `if`, and the equation between a near-miss condition and a hypothesis that differs from it in one term.

   After all of those come lemmas about terms the checkpoint does not show, in the order made, and a full check tries them after the others of every checkpoint:
   - at a case of the induction, the goal generalized, the Nat arguments of its calls made variables too, under a side condition that compares such a variable with a measure of a list (a one-argument def with a Nat result, such as `len`) and that holds of the terms it stands for under the case's hypotheses. From `(= (rev xs) (take (len xs) (rev xs)))` comes `(implies (<= (len xs) n) (= (take n xs) xs))`;
   - at a case of the induction, the usual shapes of a lemma about a def `f` of the case (or the theorem) applied to a call of another, `g`, with variables for the arguments: `f` the same on `g`'s argument (`(= (len (rev xs)) (len xs))`), a sum or difference (`(= (len (drop n xs)) (- (len xs) n))`), `f` pushed into `g`'s arguments (`(= (filter p (append xs ys)) (append (filter p xs) (filter p ys)))`, `(= (drop n (append xs ys)) (append (drop n xs) ys))`), associativity when `f` is `g`; and each under a side condition, a Nat argument against a measure or two measures equal, which must hold of a call the checkpoint shows (`(implies (<= n (len xs)) (= (take n (append xs ys)) (take n xs)))`). Calls the checkpoint shows come first;
   - at the first checkpoint, the theorem with a constant argument of its left side's call freed, as an accumulator or a stack is. When the call also runs on a list (the code still to run), that list gets any list after it, and each result of the right side becomes the call run on the rest from it, or stays, as testing agrees: lesson 6's `compile-correct` gives `(= (eval-stack-inst st xs (append (compile e) ys)) (match (eval-aexp st e) (none nil) ((some n) (eval-stack-inst st (cons n xs) ys))))`. Else each result is joined to the new variable: `(= (rev-acc x nil) (rev x))` gives `(= (rev-acc x xs) (append (rev x) xs))`. The induction such a lemma may need (lesson 6's `compile-ind`) is not suggested.
3. **A rule.** Each candidate is oriented as a rewrite rule. The left side is a call: the stuck call if it is a side, else the larger side. The right side has no instance of the left side, unless the rule only permutes its arguments, and no variable that the left side and the hypotheses lack. A candidate that is no rule this way is dropped.

Each candidate must pass 2,000 tests and say something. Candidates with fewer defs come first, then shorter ones. At most 3 are printed.

- **The name** comes from the calls it is about: `ln-app` for `(ln (app ...))`, `add-succ-right` for `(add a (succ b))`. It is never a name the file has; `decode-push-2` if `decode-push` exists.
- **The variables** are renamed in order: a parameter of the theorem of the same type gives its name, else a usual name for the type (`xs`, `n`, `x`). The types come by inference, a type left open being a type variable. Function and interface parameters keep their names and come first.
- **A disabled def** that the lemma calls is enabled for its own proof: `:hints (("Goal" :in-theory (enable push)))`.

**The full steps** run only when asked: `provable check FILE --suggest full`, `provable advise`, and the editor's panel. Each candidate gets a trial on the checker as it is just after the failed theorem. The checker is put back after each trial, so nothing it does is seen by the forms after it, or by mm0-c.

4. **Does it help?** The theorem is proved again with the lemma as a rule. A lemma that does not prove is assumed for the trial.
5. **Does the lemma prove?** It is proved first, within 20,000 steps.
6. **Hints last.** Hints are tried too: a split on a variable a call is blocked on, a split on a Bool near-miss condition, a `:use` of an interface law, and the advisor's hints (Advice). A hint is printed only when its trial proves the theorem. A normal check prints no hint.

The full steps add what was checked to each suggestion, and rank them: first those that make the theorem prove, then those that clear their checkpoint, then the rest. At each rank, a lemma that proves comes first.

```lisp
(lemma (defthm add-succ-right ...) :tested 2000 :checked (proves makes-theorem-prove))
(lemma (defthm ...) :tested 2000 :checked (needs-proof clears-checkpoint))
(hint ("Subgoal *1/1" :use ((:instance O.total (a x) (b h)))) :checked (makes-theorem-prove))
```

- `proves`: the lemma proves as it is. `needs-proof`: it passed its tests, but needs a proof of its own (a lemma before it, or a hint).
- `makes-theorem-prove`: with it, the theorem proves. `clears-checkpoint`: the checkpoint it came from is gone, but the theorem is still open. `does-not-help`: neither.
- A suggestion without `:checked` was not tried: the budget ran out.

The budget is in simplifier steps, so the same file always gets the same result: the theorem's proof in each trial gets 50,000 steps, and all the trials of one theorem 150,000 steps (a few seconds). Up to 3 lemmas about terms the checkpoint does not show get 75,000 steps of their own, and are not tried once a lemma that proves has made the theorem prove. `--suggest-budget STEPS` changes the total. `--suggest fast` is the default.

### Proof steps

A proved theorem prints only `(proven NAME)`. To see how the waterfall proved it, run `provable check FILE --steps`, or `--steps NAME,..` for some theorems. After the normal output, it prints one `(proof NAME ..)` per proved theorem, as ACL2 prints a proof and its summary. Without `--steps` the output is the same as before. For `rev-rev` (`apps/web/examples/rev.provable`):

```lisp
(proof rev-rev
  (goal "Goal" (= (rev (rev xs)) xs))
  (simplify "Goal" :no-change)
  (induct "*1"
    :on (rev xs)
    :goal (= (rev (rev xs)) xs)
    (case "Subgoal *1/2"
      :where ((xs nil))
      :goal (= (rev (rev nil)) nil)
      (simplify :opened (rev))
      (qed "Subgoal *1/2"))
    (case "Subgoal *1/1"
      :where ((xs (cons h t)))
      :ih ((= (rev (rev t)) t))
      :goal (= (rev (rev (cons h t))) (cons h t))
      (simplify :opened (rev))
      (push "*1.1"
        :from "Subgoal *1/1'"
        :hyps ((= (rev (rev t)) t))
        :goal (= (rev (app (rev t) (cons h nil))) (cons h t))
        (eliminate-destructors (= xs (cons h t)))
        (fertilize :use (= (rev (rev t)) t) :replace t :by (rev (rev t)))
        (generalize (rev t) :to rv :type (List A))
        (eliminate-irrelevance :drop ((: t (List A))))
        (induct "*1.1"
          :on (rev rv)
          :merged ((app rv (cons h nil)))
          :goal (= (rev (app rv (cons h nil))) (cons h (rev rv)))
          (case "Subgoal *1.1/2"
            :where ((rv nil))
            :goal (= (rev (app nil (cons h nil))) (cons h (rev nil)))
            (simplify :opened (app rev))
            (qed "Subgoal *1.1/2"))
          (case "Subgoal *1.1/1"
            :where ((rv (cons h2 t2)))
            :ih ((= (rev (app t2 (cons h nil))) (cons h (rev t2))))
            :goal (=
                    (rev (app (cons h2 t2) (cons h nil)))
                    (cons h (rev (cons h2 t2))))
            (simplify :opened (app rev))
            (qed "Subgoal *1.1/1"))
          (qed "*1.1")))
      (qed "Subgoal *1/1"))
    (qed "*1"))
  (qed)
  (summary :rules () :definitions (app rev) :induction (rev) :steps 644))
```

Read it from the top. Simplification leaves `Goal` as it is, so the waterfall inducts on it, following `(rev xs)`. The induction has two cases. The first closes when `rev` is opened. The second does not close, so its clause is pushed as `*1.1`. The pushed clause is fertilized with the induction hypothesis, `(rev t)` is generalized to a new variable `rv`, and `t`'s type is dropped. The new clause is then proved by an induction of its own.

- Each step is a list that starts with its name. A step that contains other steps (an induction, a case, a push) lists them after its own fields. `(qed NAME)` says that the goal of that name is proved.
- Goal names are the ones checkpoints print. The terms are Provable Lisp terms, with the same `:where` names a checkpoint would use.
- `(simplify ..)` lists what the step's proof used: `:opened` for definitions, `:rules` for theorems that rewrote, `:type-facts` for type lemmas, `:linear t` when linear arithmetic was used, and `:splits` for the case splits it made.
- `(induct ..)` gives the call it follows (`:on`), the calls merged into it, the other candidates, and the clause it inducts on. For a mutual group, `:mutual` gives the defs.
- `(hints GOAL ..)` shows the hints applied to that goal, as written.
- `(summary ..)` lists everything the proof used and how many simplifier steps it took (Theorems).
- A theorem of a mutual group prints the group's record under its own name.

`provable check FILE --mm0 NAME` prints the MM0 that an item (a def, type or theorem) added, as `(mm0 NAME "line" ..)`. This is the statements that its form added, as in the session's `.mm0` text, followed by the helpers proved while checking it (type lemmas, pushed clauses, measures). Statements of its own that a later form added on first use are listed too. Then come its proofs, read from the proof stream: one line per theorem applied, with what it proves. The proofs are cut at 24 KB. `-o CERT` writes the whole proof.

In the editor, a click on a proved item's marker shows both (README).

### Queries

`provable ask FILE 'QUERY'` lets you probe before writing a theorem:

| Query | Answer |
| --- | --- |
| `(eval term)` | The value. |
| `(simp term)` | The normal form, plus the rules used (without hints: definitions, built-in facts and the rules of the file's `defthm`s, Theorems). |
| `(test prop-or-term)` | Pass, or a shrunk counterexample. |
| `(rules f)` | Every definition and theorem that rewrites calls of `f`. |

The induction scheme the waterfall picks is printed under `PROVABLE_WF_DEBUG=1` (What the waterfall does).

### Codes and the gate

Every error and warning has a stable code, and `provable explain E021` prints a short page with a minimal example and the usual fixes.

An error ends with `:at (LINE COL)`: where the offending expression starts, counting lines and columns from 1. In an imported file it is `:at ("lib.provable" LINE COL)`. An error found while proving (a hint that cannot apply, a term in a hint that does not elaborate) is at the hint's expression, or else at the theorem's form. An error in a query (`provable ask`) is at the expression it is about in the query's text, or else at the query's start. A type error names the expression, its type, and the type its place needs, as in `"(op a2 b2) has type Nat, but the case (some b2) must return (Maybe Nat), the result type of apply-op. Did you mean (some (op a2 b2))?"`. A type the checker has not worked out yet prints as `_`. The gate also warns about hints on goals a proof never reached (W004) and theorems that are no rule (W002, W003).

## Checking the Theorems

A proof is only as good as what it proves. `provable audit FILE` says where the theorems of a file, and of what it imports, leave the defs' behaviour open. It runs five checks:

| Check | Flags |
| --- | --- |
| Vacuity | A theorem whose hypotheses were never true in testing, or whose interface has no witness impl, so it says nothing. |
| Independence | A theorem that still passes when the defs it calls are replaced by random ones, so it says nothing about them. |
| Mutation | A small change to a def under which every theorem about it still tests true. A theorem is about a def when its statement reaches the def through calls: `isort-sorted` is about `isort`, `insert` and `sorted`. Mutations include a flipped comparison, a branch returning a different value, a dropped recursive call, an off-by-one constant and swapped arguments. |
| Coverage | A def reachable from `main` that no theorem mentions, directly or through another def. |
| Unverified IO | Every `IO` def, since none of them are verified, and (once `do` blocks exist) each place a `do` block computes a pure value and never uses it. Keep `IO` thin: put the logic in a pure function the theorems cover, such as `(step state input)`. |

Every def of the file and its imports is mutated, Base aside; files that import it are not looked at. Suppose `sort.provable` (Worked Example) stated only `isort-sorted`. The audit would print, among others:

```lisp
(survivor isort :code A003
  :mutant (replace-branch (cons h t) nil)
  :differs-on ((xs (list 0)) :original (list 0) :mutant nil)
  :passes (isort-sorted))
```

That is, a sort that always returns the empty list is still sorted, and `isort-count` is missing. With it, the survivor left is `count`'s, `(off-by-one 0 1)`: nothing proved pins down what `count` counts, only that `isort` keeps it. Whether that matters is for whoever reads the audit. An audit that finds nothing prints the bare `(audit sort.provable)`.

A mutant counts as a survivor only if it differs from the def on an input the theorems are about: when every theorem calling a def on its own parameters has a hypothesis, such as `(bst t)` for `(member x t)`, a difference on an input that violates all of them is behaviour the theorems leave open. A theorem that is false as written kills no mutant and is not counted.

Testing an interface parameter uses every `defimpl` in scope, plus small lawful models: all relations on 2 or 3 elements that satisfy the interface's properties. Random functions would almost never satisfy properties like `total` and `trans`, so testing with them would skip nearly every case.

## Project and Gate

A file is a file: there are no spec, code or proof files. Each file is checked top to bottom, after the files it imports (`(import "lib.provable")`, a path relative to the importing file; a cycle of imports is E015). A name must be defined before it is used (E006), so a theorem can use only the defs and theorems that come before it, in its own file or in one it imports, as in ACL2: a theorem's rules are those proved before it, and a lemma stated after a theorem does not help it. A name defined twice, in a file or across an import, is E011.

`provable check FILE` tests every theorem, proves it, and prints the status of each item, the imported files' first, with what each proof used:

```lisp
(gate main.provable
  (proven isort-sorted :uses (sorted-insert))
  (proven isort-count :uses (count-insert))
  (open range.measure.1 :code E030)
  (blocked range-len :waits-on (range.measure.1))
  (false rev-append :counterexample ((xs (list 0)) (ys (list 1))))
  OPEN)
```

The items are the theorems, termination obligations and impl obligations. The statuses are `proven`, `open`, `false`, `blocked` (it waits on a def that is not yet admitted, or a theorem its `:use` names that is not yet proven, named in `:waits-on`) and `vacuous-risk` (its interface has no proven witness). PROVEN requires every item to be `proven`. Theorems that name each other with `:use` in a cycle are rejected and the cycle is printed (E013). There are no axioms outside Base, and `IO` defs and foreign code cannot appear in properties.

What a task requires (statements an agent must prove and may not weaken) is not a kind of file but the task's own check, as a trial's `check.sh` does in ACL2 with `:by`. `provable check FILE --require REQUIRED.provable` is that check. REQUIRED.provable lists `defthm` statements and the definitions they mention (or imports them); it is not checked on its own, since its statements may mention functions FILE is to define. The check runs the gate with `--verdict` and then prints

```lisp
(require REQUIRED.provable main.provable
  (differs rev-rev :required (((xs (List Nat))) (= (rev (rev xs)) xs))
                   :found (((xs (List Nat))) (implies (= (rev xs) xs) (= (rev (rev xs)) xs))))
  OPEN)
```

It ends PROVEN when FILE's verdict is PROVEN, each required theorem is proved in FILE (or what it imports) under its name with the same statement, compared as elaborated in FILE's scope (the parameters with their types, in any order, and the body; layout, comments and hints do not count), and each `deftype`, `defalias`, `defun`, `definterface` and `defimpl` of REQUIRED.provable is in FILE as the same form. The problems it names are `differs`, `missing` (no theorem of that name), `not-stated` (the statement does not elaborate in FILE's scope, with the error), `definition-differs` and `definition-missing`.

`--verdict` checks everything again with a separate small kernel. The elaborator does all the work that needs types or templates, so the kernel sees only concrete first-order terms:

- **Types become hypotheses.** The kernel is untyped, like ACL2's. Each parameter's type becomes a predicate hypothesis, such as `(list-of-nat xs)`. It reaches the parts of a value as a case takes it apart: in `(List Run)`, each run's `count` is known to be a `Nat`.
- **Interface functions and function parameters are uninterpreted symbols** in generic proofs, with the interface's laws as hypotheses. That is ordinary first-order logic, so no functional-instantiation rule is needed.
- **Uses at concrete impls and lambdas are replayed** by the elaborator with the instance substituted. `PROOF.cert` contains only concrete replays.
- **Integer arithmetic is the expensive part.** Each `arith` step's certificate is a tree of case splits (x ≤ k or x ≥ k+1), with integer rounding cuts and, at each leaf, a nonnegative linear combination of hypotheses that sums to a contradiction.

The kernel's rules are equality, instantiation, definition equations, constructor facts, induction, Bool reasoning, and the three arithmetic steps just named. The design target is about 1,500 lines, a third of it bignum and linear arithmetic, with a machine-checked soundness proof as Milawa had. `-o PROOF.cert` writes the expanded proof, in the same s-expression syntax.

## Extraction

A proved file can be extracted to run in another language. `provable extract FILE` renders FILE and what it imports, Base first, to Common Lisp; `--target LANG` names the language (`common-lisp`, the default and the only target so far; another name is E001). The output goes to stdout as one text, or with `-o DIR` to one file per Provable Lisp file, each loading what it imports.

What is extracted is the checked program, not its text: types, defs (a `mutual` group's members each), interfaces and impls. Theorems are proofs, not code, and are not extracted: the verdict stays `provable check`'s. A `main` def runs at the end of the file, so `sbcl --script out/main.provable` prints what `provable run` prints.

In Common Lisp each constructor is a struct with a positional constructor, `(make-point 1 2)`, a predicate `point-p` and accessors `point-x`. Lists are lists, `none` is `nil`, and `(some x)` is a struct. A constant is a function of no arguments, `(limit)`, computed once when the file loads. A function parameter is an ordinary function argument (`#'inc`, or a lambda), and an impl is a function returning a struct of its methods. Arithmetic, `=`, `size` and `print` keep Provable Lisp's meaning through a small prelude: Nat `-` stops at 0, `(/ x 0)` is 0, `=` compares strings with case, and `print` shows `(list 1 2)` and `(some 3)`. The code is in the package `provable-user`, which shadows the Common Lisp names it defines, so Base's `append` keeps its name. Common Lisp reads names without case, so two names that would be one there (a type `Leaf` and a constructor `leaf`, or a constructor `p` with a field `x` and a def `p-x`) are E040.

## Worked Example: Generic Insertion Sort

`sort.provable` holds the defs and then the theorems about them, each theorem after the lemmas it needs. `Order` and its witness `NatOrder` come from Base. `sorted` and `count` say what a sort must do; `insert` and `isort` do it:

```lisp
(defun sorted ((O (Order T)) (xs (List T))) Bool
  (match xs
    ((cons a (cons b t)) (and (O.le a b) (sorted O (cons b t))))
    (_ true)))

(defun count ((x T) (xs (List T))) Nat
  (match xs
    (nil 0)
    ((cons h t) (+ (if (= h x) 1 0) (count x t)))))

(defun insert ((O (Order T)) (x T) (xs (List T))) (List T)
  (match xs
    (nil (list x))
    ((cons h t) (if (O.le x h) (cons x xs) (cons h (insert O x t))))))

(defun isort ((O (Order T)) (xs (List T))) (List T)
  (match xs
    (nil nil)
    ((cons h t) (insert O h (isort O t)))))

(defthm count-insert ((O (Order T)) (x T) (y T) (xs (List T)))
  (= (count x (insert O y xs)) (count x (cons y xs))))

(defthm le-flip ((O (Order T)) (a T) (b T))
  (implies (not (O.le a b)) (O.le b a))
  :hints (("Goal" :use ((:instance O.total (a a) (b b))))))

(defthm sorted-insert ((O (Order T)) (x T) (xs (List T)))
  (implies (sorted O xs) (sorted O (insert O x xs))))

(defthm isort-sorted ((O (Order T)) (xs (List T)))
  (sorted O (isort O xs)))
(defthm isort-count ((O (Order T)) (x T) (xs (List T)))
  (= (count x (isort O xs)) (count x xs)))
```

```lisp
(gate sort.provable
  (proven count-insert)
  (proven le-flip)
  (proven sorted-insert :uses (le-flip))
  (proven isort-sorted :uses (sorted-insert))
  (proven isort-count :uses (count-insert))
  PROVEN)
```

How the agent got there:

1. `isort-sorted` alone was stuck on `(sorted O (insert O h (isort O t)))`. `:suggest` offered the generalized lemma `sorted-insert`, which survived testing.
2. `sorted-insert` was stuck in the step case where `(O.le x h)` is false, with the goal `(O.le h x)`. That follows from the law `O.total`, which is no rule; the lemma `le-flip` uses it by name and is a rule from then on.
3. `isort-count` went the same way through `count-insert`, which the waterfall proves outright.

Nothing mentions a concrete ordering, so `(isort NatOrder xs)` gets both properties for free.

## Workflow

1. Write the defs and the theorems they must satisfy. Run `provable check FILE`, which tests every theorem before proving it, until nothing is `false`. If a theorem you were given is false and the code looks right, report the counterexample.
2. Run `provable audit FILE` and look at the survivors: each is behaviour no theorem pins down.
3. Run `provable check FILE`: the waterfall tries every theorem.
4. When a theorem fails, read its checkpoints: `:suggest` first, then `:near-misses`, then `:blocked`. Test any lemma with `(test ...)` before proving it, or ask `provable advise`. Put a lemma before the theorems that need it.
5. Orient lemmas toward simpler terms, with the complicated side on the left. Prefer several small lemmas that the waterfall proves outright to hints.
6. Finish when the gate prints PROVEN, then run `--verdict`: `(verdict FILE PROVEN)` is mm0-c's.

**Larger programs.** A program of a few hundred lines needs lemmas in layers, as in any prover:
- Write helpers (node builders, rotations, rebalancing) as ordinary non-recursive defs. Don't restructure code to suit the prover.
- Prove each fact about a helper once, at the helper, such as `(= (to-list (bal l k v r)) (append (to-list l) (cons (entry k v) (to-list r))))`, before the recursive operations that call the helper, so it is a rule there.
- Prove an invariant through a simpler view of the data where one exists: a search tree is one whose `to-list` is sorted, so facts about lists carry over.
- Work on one lemma at a time with `--only`, and run the whole gate at the end.

More in subguides, via `provable guide TOPIC` (the files in `docs/guides/`). Only `base` describes the tool as it is. The others are **planned** features: their pages are designs, and the forms they describe are errors today.

| Topic | Status | Covers |
| --- | --- | --- |
| `base` | implemented | The standard library's signatures and properties. |
| `io` | planned | `IO` actions and `do` blocks, files, sockets, processes, concurrency; `extern` (foreign code, which must return `IO`). Today: `print` only. |
| `arrays` | planned | Single-owner arrays with in-place writes, and the properties relating them to lists. |
| `par` | planned | Parallel calls `(par a b)`, which the logic sees as a pair, and balancing work. |
| `ints` | planned | `U8`, `U32` and `U64` with wraparound, and conversions. |
