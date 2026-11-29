# Canon v2: Lisp Core Guide

Canon is a typed Lisp for writing programs, the spec they must meet, and proofs that they meet it. Its logic is Boyer and Moore's (NQTHM, ACL2): total first-order functions over datatypes, with induction. Each property in a spec is an ordinary Bool term, so every property can be run and tested.

**Status:** the core in this guide is implemented by the `canon` command in this directory, with mm0-c as the kernel; `test/spec/` has a case for each feature. Only the `base` subguide is implemented. `io`, `arrays`, `par` and `ints` are **planned, not implemented**: their pages are designs for future work. Until they land, the only action is `print`, there is no input, and there are no arrays, parallel calls, fixed-width integers or `Nat`/`Int` conversions. This tab is v2. Compared with v1 (the next tab), the syntax is s-expressions, the proof language is four steps, and the details live in the tool's own feedback rather than in this guide. The proof language is being replaced by `defthm` and an ACL2-style waterfall: see Theorems.

Everything the tool prints is an s-expression in the same language you write: goals, counterexamples, suggested lemmas, certificates. Copy a stuck term straight into a lemma. When this guide is silent, ask the tool (see Feedback).

## Hello, World!

```lisp
(defun main () (IO Unit)
  (print "Hello, world!"))
```

| Command | What it does |
| --- | --- |
| `canon run FILE` | Runs `main`. |
| `canon check PROOF.canon` | The gate: ends with SPEC-PROVEN or SPEC-OPEN. |
| `canon check PROOF.canon --only a,b` | Checks only those items, and what they cite (for a `defthm`, every property before it: Theorems): a quick run while working on a proof. Ends ITEMS-PROVEN or ITEMS-OPEN. |
| `canon ask FILE 'QUERY'` | Asks the checker a question (see Feedback). |
| `canon advise FILE NAME` | Proposes edits that make a failed `defthm` prove (see Theorems, Advice). |
| `canon audit SPEC.canon` | Checks how strong the spec is (see Checking the Spec). |
| `canon explain CODE` | A short page with an example for any error code. |
| `canon guide TOPIC` | Subguides: `base` (implemented); `io`, `arrays`, `par`, `ints` (planned: designs only). |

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
- **Forms:** `(match e (pattern body) ...)` must be exhaustive, and patterns nest, with `_` as a wildcard. Also `(if c a b)`, `(let ((x e) ...) body)`, and `(list 1 2 3)`. The Bool values are `true` and `false`.
- **Every type must be inhabited.** A `deftype` needs at least one constructor buildable without already having a value of the type, so `(deftype Void (loop (v Void)))` is rejected.
- **Every type gets a built-in `(size x)`**, which counts constructors, including through nested types such as `(deftype Sexp (atom (n Nat)) (seq (items (List Sexp))))`. Numbers, Bools and strings count 0. Like any def, `size` unfolds when the constructor is known, so `(size (node l v r))` is `(+ 1 (size l) (size r))` and a field is smaller than its parent by `auto`. A member of a list field takes `(induct items)`. So `size` works as a measure anywhere.
- **All values are first-order data,** so `=` is structural equality at every type, and anything can be printed or generated for tests.
- **Function parameters are templates.** A parameter of type `(-> A B)` takes a def name or a `(fn ...)` lambda at compile time, and the lambda may capture variables. Each distinct argument compiles to its own first-order function, so no function value ever exists at runtime or in the logic. In a recursive call, a template argument must be the parameter itself, or a term that does not mention the def's template parameters. Otherwise compilation would create a new function at every level.
- **Partial operations return `Maybe`** (`none` or `(some x)`); `(?? m d)` unwraps with a default. The only defaults in the language are arithmetic conventions: `Nat` subtraction truncates at 0, `(/ x 0)` is 0, and `(% x 0)` is `x`.
- **Definitions come before use,** and there is no mutual recursion. For two functions that call each other, write one def with an argument that selects which part runs, and a `size` measure.

**Termination.** Recursion must terminate. The checker accepts calls where some ordering of the arguments, compared lexicographically, gets structurally smaller, and it tries the orderings itself (of up to three arguments). `(induct (f ...))` follows such a def like any other. A recursive call may appear in an `if` test, as in `(if (< h (mx t)) (mx t) h)`; the tests around it justify it, but a test containing a recursive call does not justify the calls under it. A recursive call may not take another one as an argument, in any def (E009): `(comp l (comp r acc))`, the accumulator style, is rejected; compute the inner call in a separate def, or build the result with `append` and prove a lemma about it. Otherwise add a `Nat` measure:

```lisp
(defun range ((lo Nat) (hi Nat)) (List Nat)
  :measure (- hi lo)
  (if (>= lo hi) nil (cons lo (range (+ lo 1) hi))))
```

Each call creates an obligation that the measure decreases. **A def is admitted only once all its obligations are proven,** and they are proven without the def's own equation. An obligation that mentions the def itself, as nested recursion like `(f (f n))` would, is rejected. The checker tries `auto` first. One that fails becomes an open obligation (`range.measure.1`). Prove it in `PROOF.canon` by citing lemmas, as in `(defproof range.measure.1 (use len-drop))`; a measure obligation's proof takes only `(use name ...)`. The obligation sees the parameters' types, so lemmas about typed values apply.

An unadmitted def still runs, so you can test it, but proofs cannot use its equation. A property whose proof needs it is reported `blocked`, never `proven`. Without this rule, `(defun bad ((n Nat)) Nat :measure n (+ 1 (bad n)))` would give the equation `(= (bad n) (+ 1 (bad n)))`, from which anything follows. Defs returning `IO` are outside the logic and may loop freely.

## Interfaces

An interface is a set of functions plus the properties they must satisfy. An impl supplies the functions.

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

A property about `sort` is proven once, generically. In that proof `O.le` is an unknown function, and the interface's properties are its only hypotheses. Each use at a concrete impl is then checked by replaying the proof with the impl substituted, the same way templates compile. Each impl's properties are obligations of their own (`NatOrder.trans`). The checker tries `auto` on them, and any that fail become open obligations.

**An interface needs a witness.** If an interface's properties contradict each other, every generic property over it is vacuously true. So each interface that a spec property quantifies over must have at least one `defimpl` with all its obligations proven. Until then, the gate reports those properties as `vacuous-risk`. Base's `Order` has `NatOrder`.

## Properties

A property is a named Bool term that must be `true` for every value of its parameters. The spec is the set of properties in `SPEC.canon`; lemmas in `PROOF.canon` are properties too.

```lisp
(defprop len-append ((xs (List A)) (ys (List A)))
  (= (len (append xs ys)) (+ (len xs) (len ys))))

(defprop len-map ((f (-> A B)) (xs (List A)))
  (= (len (map f xs)) (len xs)))
```

Hypotheses are written with `(implies hyp concl)`.

**Rules.** A proof uses a property only when it cites it, with `(use name)` or `(use (name args))`. There are no global or file-wide rules. (That is `defprop`'s rule. For `defthm`, every proved theorem is a rule for the ones after it: see Theorems.)

- **A bare name is a rewrite rule.** A conclusion `(= l r)` rewrites `l` to `r`, a conclusion `(not P)` rewrites `P` to `false`, and any other conclusion `P` rewrites `P` to `true`.
- **A rule's hypotheses are conditions**, and a condition must close without any other rule. `auto` simplifies it by definitions and the built-in facts, then checks it against the goal's hypotheses with propositional logic, equality and linear arithmetic. A condition that needs another lemma is not closed: cite that lemma's instance, or the rule's own instance.
- **Every variable of a rule must occur in its left side.** In `(implies (and (all-lt t b) (>= x b)) (not (in x t)))`, `b` occurs only in the hypotheses, so the bare name never fires. Cite an instance instead: `(use (all-lt-not-in x v l))`.
- **Rules rewrite the goal, not the hypotheses against each other.** To use a rule about a hypothesis, cite its instance; the instance is then a hypothesis itself.
- **A left side may contain a call of a non-recursive def,** such as `(len (twice xs))` or `(decode (push x rs))`. Such a rule is tried before the call opens, including when the call appears by unfolding: `(decode (encode (cons h t)))` becomes `(decode (push h (encode t)))`.
- **An inequality is also a fact for the arithmetic.** A conclusion such as `(<= (len (small xs)) (len xs))` is a fact about every instance of its side that mentions all the variables, here each `(len (small ...))`, under the same rule for conditions.
- **An instance is a hypothesis.** `(use (name args))` adds the property at those arguments as a hypothesis of the goal, and its own hypotheses are then part of what the case must satisfy.

**Only proven properties are rules.** A proof that cites an unproven property with `use` is reported `blocked`, waiting on it, and is checked once the property is proven.

There is no `exists`. State existence by writing the function that finds the witness and saying what it returns:

```lisp
(defprop index-of-found ((x Nat) (xs (List Nat)) (i Nat))
  (implies (= (index-of x xs) (some i))
           (= (nth xs i) (some x))))
```

A "for all" inside a hypothesis becomes a predicate such as `(all (fn (x) (> x 0)) xs)` from Base, or your own recursive one.

## Proofs

A proof is `(defproof name step ...)`. (A `defthm` has no proof steps; see Theorems.) The steps run in order, and **whatever goal remains at the end is closed by `auto`**. Most proofs are one line:

```lisp
(defproof len-append (induct))
```

| Step | Meaning |
| --- | --- |
| `(use h ...)` | Adds hints for the rest of this scope. A property with all its arguments, like `(O.total x h)`, is added as a hypothesis. A bare property name is added as a rewrite rule (see Rules under Properties). Before `induct`, an instance is a hypothesis of each case's goal, at that case's variables; it is not part of what is inducted on. Inside a `(case ...)`, it is a hypothesis of that case only. |
| `(induct)` | Induction, closing every case with `auto`. With no argument it follows the first recursive call in the conclusion whose shrinking arguments are variables. `(induct xs)` picks a variable; `(induct (f a b))` follows a call. |
| `(cases e)` | Splits on a datatype value (one case per constructor) or a Bool. |
| `(case pattern :if guard step ...)` | Inside `induct` or `cases`: extra steps for one case, which is written as it appears in the function followed. Cases you don't list are closed by `auto`. |
| `(have term step ...)` | Proves `term` with the steps (default `auto`), under the current case's hypotheses (its tests, and the property's own `implies` hypotheses), then adds it as a hypothesis. It is about this goal's variables only. A fact needed at other arguments, such as inside its own induction, is a lemma: a `defprop` cited with `use`. |
| `(auto h ...)` | Closes the goal now, with extra hints. |
| `?` | Prints the case it is in, as `:where` patterns and `:hyps` guards, and the property's goal, and leaves the goal open. Under `induct` or `cases` it goes inside a `(case ...)`. |
| `todo` | Leaves the goal open. |

**Cases in detail.** A case's pattern is the followed def's top-level pattern, and its variables are yours to name: `(case (node l v r) ...)` binds `l`, `v` and `r` for the steps inside, whatever the def calls them. A pattern may nest, as `(case (cons (run n x) t) ...)`, under `induct` and under `cases` alike. The names a pattern binds may be used in the steps inside, including the arguments of cited instances: `(case (node l v r) (use (all-lt-not-in x v l)))`. A match on another variable inside the def is a split of its own: write it inside the case, `(case (cons _ ft) (cases xs (case (cons h t) ...)))`, and `ask (plan p)` shows such cases with `:where`. A def that tests with `if` before it matches, as `(take n xs)` tests `(= n 0)`, has the top-level pattern `_`: write `(case _ :if (not (= n 0)) (cases xs (case (cons h t) ...)))`, as `plan` shows it. For an `if` in the body, `:if` takes any Bool term in the case's names; for nested ifs, conjoin their tests, `:if (and (> n 0) (not (= x y)))`, or negate one for its else branch. Non-recursive defs open as soon as they are met, so a goal never shows them; a rule whose left side mentions one is still tried first (Properties).

Inside an induction, `ih` is the property itself, citable at smaller arguments. Its parameters are the property's, in order. Under `(induct x)`, any argument whose `x` position is a strict subterm of `x` is allowed, so a tree proof can use both `(use (ih l))` and `(use (ih r))`. Under `(induct (f ...))`, any arguments where `f`'s measure is smaller are allowed, and `auto` checks that. `auto` uses `ih` at the recursive calls' arguments by itself; cite it elsewhere when the other parameters must change, as in `(use (ih t (+ acc h)))` for an accumulator. A def whose order is over several arguments, such as `merge`, which recurses on either list (a lexicographic order, or a `:measure` over several parameters), is the exception: under `(induct (merge xs ys))` the induction hypotheses are at its own calls only, and `ih` can't be cited (E022).

**What `auto` does**, completely. Nothing outside this list runs:

1. **Unfold definitions** by Canon's rule. A recursive def unfolds only when its `match` picks a single branch without testing a variable. So `(len (cons h t))` opens, but `(len t)` does not, and neither does `(sorted O (cons h (insert O x t)))`, whose pattern would have to test the unknown tail. A test of the def's own recursive result is no obstacle: `(encode (cons h t))` opens to `(push h (encode t))` though `push` matches on `(encode t)`. An `if` in the body is no obstacle: `(insert O x (cons h t))` opens, and step 3 splits on `(O.le x h)`. Non-recursive defs always open.
2. **Rewrite with the cited rules only**, left to right, each condition closed as Rules describes. Built-in facts apply too: Bool and `if` simplification, constructors injective and distinct, equalities among the hypotheses, and arithmetic normalized. A rule that only permutes its arguments, such as commutativity, fires only when the result is smaller in a fixed term order. When rewriting with properties does not end, `auto` stops and reports `:looped` with the rules that cycled.
3. **Split** on each remaining `if` and `match`, including an `if` inside an arithmetic hypothesis. An `if` that blocks a call, as in `(len (if c xs ys))`, is first lifted out of it: `(if c (len xs) (len ys))`.
4. **Decide** each case by propositional logic, equality and linear arithmetic over `Nat` and `Int`, using every hypothesis, whatever the goal. Contradictory hypotheses such as `(= (+ 1 (len t)) 0)` close the case, and an integer `(not (= a b))` is split into `(< a b)` and `(> a b)`. Two calls of one function are equal when their arguments differ only in numbers the arithmetic shows equal: with `(< n 1)`, `(take (- m n) l)` is `(take m l)`. `Nat` subtraction becomes `(if (>= a b) (- a b) 0)` over `Int` first, so obligations like `:measure (- hi lo)` go through.

It never invents a lemma, never generalizes, never chains rules, and treats `(* x y)` as an opaque term unless one side is a constant. When it gets stuck, the report shows the case exactly as left after step 3 (next section). Every run leaves a certificate that the kernel replays, so automation is never trusted.

**Why structured.** The agent chooses inductions, case splits and generalizations; `auto` stays simple, so its behaviour is easy to predict. A bare `(defproof name)` means "automation decides". Today that is `auto`. If automation later gains automatic induction or generalization, existing proofs keep working.

## Theorems

**Status:** `defthm` is replacing `defprop` and `defproof` (`docs/adr/0003-committed-waterfall.md`). Both work today, and one file may use both, but a name belongs to one of them (E011). The two sections above describe the old forms and stay until `defthm` has replaced them. This section describes `defthm` as implemented: global rules, theories, hints on `"Goal"`, and a waterfall that simplifies, inducts and pushes. Goal names, hints on subgoals and checkpoint reports are planned. Names follow ACL2, and each difference from ACL2 known so far is listed where it applies.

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
(gate main.canon
  (proven append-nil)
  (proven append-assoc)
  (proven rev-append :uses (append-nil append-assoc))
  (proven rev-rev :uses (rev-append))
  SPEC-PROVEN)
```

- **The form** is `(defthm name ((param Type) ...) body option ...)`. The parameters and body are a property's, with `implies` for hypotheses, so a theorem is tested before it is proved: a false one is `(false name :counterexample ...)`.
- **Nothing is cited.** `rev-rev` used `rev-append` as a rule, and `rev-append` used `append-assoc`. Theorems are proved in file order, and each sees the rules of the theorems before it. Moved to the top, `rev-rev` still proves: without `rev-append` the waterfall generalizes, as ACL2 does (What the waterfall does). But `(defthm rev-append-nil ((xs (List A)) (ys (List A))) (= (append (rev xs) (append ys nil)) (append (rev xs) ys)))` above `append-nil` is stuck, and below it is proved by simplification.
- **The gate** prints `(proven name)` and the other statuses as for properties. `:uses` lists the theorems given by a `:use` hint, then those whose rules the proof used, oldest first.
- **A failure** prints the theorem's key checkpoints, as ACL2 does: `(checkpoint name :goal-name "Goal" ...)` for the goal the first simplification left, then one for each clause that failed under the induction (`:goal-name "Subgoal *1/1'"`), with the fields of a stuck report (Feedback): `:where`, `:hyps` (now with the induction hypothesis), `:goal`, `:blocked`, `:near-misses` (every enabled rule whose condition failed there, up to 8), `:counterexample`, `:suggest`. A theorem that runs out of steps (a rewriting loop, or a search too long for the budget of 110,000 steps, shared by the whole proof) prints one checkpoint at the goal where the steps ran out, `(checkpoint name :goal-name "Subgoal *1/3" :steps 110000 ...)`, with `:looped` and `:rewrites` for a loop, as under Feedback, or else `:opened` (the defs that opened most) and `:splits`. The item is then `(open name :code E021)`.
- **`--only` proves the theorems before a `defthm` too.** A `defthm` cites nothing, so `--only rev-rev` first tests and proves every property before `rev-rev` in the file, as the full check does, without printing them, and `rev-rev` has their rules. The items after it are not checked. It takes as long as checking the file up to that item.
- **`canon ask` proves the file's theorems first**, silently, as `--only` does. `(simp term)` then uses their rules and the theory at the end of the file, and its `:rules` lists the theorems it used after the defs it opened. `(rules f)` lists a theorem as `(defthm name)`. `(plan name)` still shows the induction `(induct)` would choose, which need not be the waterfall's.

| Option | Meaning |
| --- | --- |
| `:hints (("Goal" hint ...))` | Advice for the proof (Hints below). |
| `:rule-classes :rewrite` | The default. `(:rewrite)` is the same. |
| `:rule-classes nil` | Proved, but no rule. |
| `:otf-flg t` | Push the clauses the first simplification leaves (`*1`, `*2` ..) and prove each by its own induction, instead of abandoning them to induct on the original goal (What the waterfall does, step 3). |

A misspelt option, hint or rule class, such as `:rule-classes :linear`, is an E020 error naming it. That theorem is then `(open name :code E020)` and is no rule, and the rest of the file is checked. A theorem that uses it with `:use` is `(blocked name :waits-on (it))`.

### Rules

Every proved `defthm` is a `:rewrite` rule for the theorems after it, unless it has `:rule-classes nil`.

- **The conclusion's form decides the rule.** `(= l r)` rewrites `l` to `r`. `(= x r)`, with `x` a variable, rewrites `r` to `x`. `(not P)` rewrites `P` to `false`, as `(= P false)` does. Any other conclusion `P` rewrites `P` to `true` in the goal, including in an `if` test.
- **Hypotheses are conditions,** relieved as for cited rules (Properties), without other rules. A condition that needs another rule fails, and the rule is listed in `:near-misses`. ACL2 backchains: it relieves a condition by rewriting it with the other rules.
- **Every variable must occur in the left side,** or in the conclusion if the rule is not an equation. Otherwise the theorem is proved but is no rule, and warning W003 names the variables. In `(implies (and (all-lt xs b) (>= x b)) (= (mem x xs) false))`, `b` is such a variable, so the theorem gets `(warning all-lt-not-mem :code W003 "..." :vars (b))`: give the instance with `:use` (Hints). ACL2 makes the rule and binds `b` by searching the hypotheses.
- **Order.** At each term the rules are tried before the term's def opens, newest first: the theorem proved last is tried first, as in ACL2. The same order lists `:near-misses`.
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

- **W002: a rule about a non-recursive def.** A non-recursive def below the head of a rule's left side opens before the rule is tried there, so the rule may never fire. Such a rule gets ACL2's warning:

  ```lisp
  (defun max2 ((a Nat) (b Nat)) Nat (if (<= a b) b a))
  (defthm max2-assoc ((a Nat) (b Nat) (c Nat))
    (= (max2 (max2 a b) c) (max2 a (max2 b c))))
  ```

  ```lisp
  (warning max2-assoc
    :code W002
    "the rule's left side calls the non-recursive def max2, which opens before the rule can match there"
    :defs (max2))
  ```

  To use the rule, disable the def (Theories). A def at the head, as in `(= (max2 a b) (max2 b a))`, gets no warning, since the rules at a term are tried before its def opens. ACL2 warns there too.

### Theories

The event `(in-theory (disable name ...))` disables names for the theorems after it in the file. `(in-theory (enable name ...))` enables them again. A name is a theorem, meaning its rule, or a def, meaning its unfolding.

- **A disabled theorem** is no rule.
- **A disabled def** does not open, whether it is recursive or not, except on constant arguments, which are still evaluated. It stays closed under a recursive call too: with `(defun dbl ((xs (List Nat))) (List Nat) (app xs xs))` disabled, `(= (len (dbl xs)) (* 2 (len xs)))` is stuck at `(len (dbl xs))` and wants a rule about `(len (dbl xs))` or `dbl` enabled. That evaluation is ACL2's executable counterpart, which `(disable f)` leaves enabled.
- **A disabled def keeps its type lemma.** Every def returning a datatype or a number has one, proved from its definition (ACL2's `:type-prescription` rule), and it relieves a rule's type conditions about the def's calls. With `(defun dbl ((xs (List Nat))) (List Nat) (append xs xs))` disabled, a rule about `(len (dbl xs))` rewrites `(len (dbl (dbl xs)))`: its condition that `(dbl xs)` is a `(List Nat)` holds by `dbl`'s type lemma.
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
| `:induct (f a ...)` | Induct at once, without simplifying first, by `f`'s scheme, as `(induct (f ...))` does (Proofs). `f` must be recursive (E020). |
| `:induct x` | Induct at once on the variable's type. |
| `:induct t` | Induct at once, by the waterfall's own best candidate (step 3 below), skipping the first simplification, as ACL2's `:induct t`. |
| `:use (item ...)` | Each item is a theorem name, or `(:instance name (var term) ...)`; a law of an interface parameter counts as a theorem, by its name (`(:instance O.total (a x) (b y))`). Each becomes a hypothesis of the goal. A variable left unbound is this theorem's variable of the same name. Binding a name that is not a variable of the used theorem is E020. Theorems with `:rule-classes nil` can be used. |
| `:in-theory (enable ...)`, `(disable ...)` | The theory for this proof (Theories). |

`:do-not-induct t` stops after the first simplification: no induction is tried. `:cases (t ...)` splits every case of the proof on each term (a term of a datatype splits by its constructors, as `(cases t)` in a `defproof`). `:do-not (p ...)` names processes not to use: `induct` is `:do-not-induct t`; on `"Goal"`, `fertilize`, `generalize` and `eliminate-irrelevance` rule those steps out everywhere in the proof (What the waterfall does, step 4); `preprocess`, `simplify` and `eliminate-destructors` are accepted and have no effect yet, nor has `:do-not` on a subgoal other than for `induct`; any other name is E020.

Hints may also be given on an induction case of the induction on the original goal, `"Subgoal *1/k"`, with the names `CANON_WF_DEBUG=1` prints (the cases are numbered n down to 1 in the def's order, as ACL2 does). There `:use`, `:cases`, `:in-theory`, `:do-not-induct` and `:do-not` apply while that case, and what is pushed from it, is proved. Their terms are written over the theorem's variables, and in the case they stand for the case's values: in the step case of an induction on `xs`, `xs` is the case's list. A hint on a goal the proof never reaches is warning W004. `:expand (call ...)` opens each call named wherever it occurs, whatever Canon's unfolding rule or the theory says (as ACL2's `:expand`): with `ln` disabled, `:expand ((ln (cons x xs)))` proves `(= (ln (cons x xs)) (+ 1 (ln xs)))`; on a case, `("Subgoal *1/1" :expand ((ln xs)))` opens the case's `(ln (cons h t))`. `:induct` on a case, and hints on other goal names (`"Subgoal *1/2'"`, `"Subgoal *1.1/1"`), parse but are not implemented yet: the gate leaves the theorem open with E016 (`the hint :induct on "Subgoal *1/2" is not implemented yet`) and checks the rest of the file.

### What the waterfall does

A theorem goes through these steps, in order, and nothing outside this list runs:

1. **Test.** A counterexample stops it with `false`.
2. **Simplify** the whole goal: `auto`'s four steps (Proofs), with the enabled rules and the theory in place of cited rules. If every case closes, the theorem is proved.
3. **Induct on the original goal**, not on the cases simplification left. Each call of a recursive def whose measured argument is a variable suggests a scheme, and so does a parameter's type. Each candidate is scored by the share of its arguments that are variables the recursion changes. Candidates that change a common variable to the same term, and agree on every variable both change, are merged into one scheme with all their substitutions (only defs with one recursive call merge). A candidate that changes a variable another call holds fixed is flawed, and comes after the rest. **Only the best-scored candidate is tried.** In `(= (take n (zip xs ys)) (zip (take n xs) (take n ys)))`, the calls of `zip` and `take` merge into one scheme, which changes `n`, `xs` and `ys` together, and it proves the theorem. ACL2 also inducts on the original goal once it has split the goal and pushed a subgoal, unless `:otf-flg t` is given. With `:otf-flg t` Canon does the same as ACL2: each clause the first simplification leaves is pushed (as `*1`, `*2` ..) and proved by its own induction, and the original goal is not inducted on. `(= (butlast (append xs ys)) (butlast-concat xs ys))`, which splits on `(null ys)`, proves either way: with `:otf-flg t` as `*1` and `*2`, without it by the induction on the original.
4. **Each induction case is simplified.** A case that simplification cannot close is **pushed**:
   - Its clause (the case's hypotheses and goal) is cleaned. Literals that add nothing are dropped: `true`, exact repeats, conjunctions of other literals, and facts about a variable that occurs nowhere else.
   - **Destructors are eliminated.** A variable `x` that the clause knows is a cons (a hypothesis `(consp x)`, as in the case `(cons h t)` of a match), and whose `(car x)` or `(cdr x)` occurs, becomes `(cons a d)` throughout, with `a` and `d` fresh variables; its type hypothesis gives them their types (for a `(List Nat)`, `a` is a `Nat` and `d` a `(List Nat)`). A part that is itself known to be a cons is taken apart the same way. Nothing is lost: the clause about `a` and `d` is equivalent to the one about `x`. A `(car e)` or `(cdr e)` of anything else stays as it is.
   - The clause is then simplified on its own (step 2). If that does not prove it, a hypothesis `(= x y)` between two variables is used to replace `x` by `y` throughout (nothing is lost), and the steps below may replace the clause by one that implies it. They can lose provability (the new clause may be false where the old one is true), so the tester checks each new clause first, and a step whose clause it falsifies is not taken (`CANON_WF_DEBUG=1` shows it as `(miss generalize :clause .. :counterexample ..)`). `:hints (("Goal" :do-not '(fertilize generalize)))` rules them out.
   - **Fertilize:** an equality hypothesis, such as the induction hypothesis, is used up. If one side of `(= l r)`, say `r`, occurs in the goal and `l` does not, `r` is replaced by `l` in the goal (only in its right side, when the goal is an equation with `r` on both sides) and the hypothesis is dropped. In `rev-rev`, the case `(= (rev (append (rev d) (list a))) (cons a d))` under `(= (rev (rev d)) d)` becomes `(= (rev (append (rev d) (list a))) (cons a (rev (rev d))))`, as in ACL2. Simplification has already rewritten with the hypothesis, so `r` may be what it rewrote `l` to; when putting `l` back leaves no term for generalization to share, the hypothesis is only dropped (in `rev-append`'s case, `(= (append (append (rev ys) (rev t)) (list h)) (append (rev ys) (append (rev t) (list h))))` loses `(= (rev (append t ys)) (append (rev ys) (rev t)))`).
   - **Generalize:** a call common to both sides of the goal, or to a hypothesis and the goal, becomes a fresh variable, with the type of the call's result as a hypothesis (the largest such calls, all at once). `rev-rev`'s case becomes `(= (rev (append rv (list a))) (cons a (rev rv)))` with `rv` a `(List A)`, which is proved by induction on `rv`. The case is that clause's instance at `rv := (rev d)`.
   - **Eliminate irrelevance:** hypotheses that share no variable with the goal, nor with the hypotheses that do, are dropped (a type hypothesis links no variables: it stays when its variable does). `rev-rev`'s generalized case loses `d`'s type, as ACL2's does. An unrelated hypothesis kept in a pushed clause can win its induction with calls on its own variables.
   - The clause is then proved by step 3, on its own. A pushed clause may push once more, two levels in all. In `(implies (>= n (len xs)) (= (take n xs) xs))`, the case `(= n 0)` is `(= nil xs)` under `(<= (len xs) 0)`, which is pushed and proved by an induction of its own.
   - If a pushed clause is not proved, the theorem fails. No other candidate is tried.
5. **On failure,** the gate prints the key checkpoints: the goal step 2 left, and the cases of step 4 that failed, by their goal names.

A rewriting loop is reported with `:looped`, as under Feedback. `CANON_WF_DEBUG=1` prints on stderr the candidates with their scores, the goal names as ACL2 prints them (`*1 (the initial Goal) is pushed for proof by induction`, `Subgoal *1/2`, `*1.1 (Subgoal *1/1') is pushed for proof by induction`; ACL2 counts simplification steps in primes, `Subgoal *1/1'5'`, where Canon gives the simplified clause one prime), each pushed clause in the kernel's syntax, and which step proved each theorem. Its format is not fixed.

So `rev-rev`, `(= (len (rev xs)) (len xs))`, `(= (count n (rev xs)) (count n xs))` and the like prove with no lemma, as in ACL2 (`bench/generalize/`).

**Not in the waterfall yet** (planned, as in ACL2): hints on pushed goals.

### Advice: `canon advise`

The waterfall commits to one route and never searches. When a theorem fails, `canon advise FILE NAME` searches for you, outside the checked semantics: it reruns the theorem, reads its key checkpoints and proposes edits to the file. A proof never depends on the advisor. An edit it proposes is ordinary source, and once it is in the file the file proves without the advisor.

```lisp
(advise rv-ln
  (lemma
    (defthm rv-ln-lemma
      ((ys (List A)) (h A))
      (= (ln (app ys (cons h nil))) (+ 1 (ln ys))))))
```

That is the advice for `rv-ln`, `(= (ln (rv xs)) (ln xs))`, when there is no lemma about `(ln (app xs ys))` and the theorem has `:hints (("Goal" :do-not '(fertilize generalize)))` (without that hint the waterfall fertilizes and generalizes the same way itself, and proves it). Its step case is stuck at `(= (ln (app (rv t) (cons h nil))) (+ 1 (ln t)))` under the induction hypothesis `(= (ln (rv t)) (ln t))`. To apply the edit, put the `defthm` before the theorem.

The candidate lemmas come from each checkpoint, in this order:

- **Generalized checkpoints.** The checkpoint's clause as a lemma. First it is cross-fertilized: an equality hypothesis, such as that induction hypothesis, has one side replaced by the other in the goal and is dropped. Then each subterm that occurs twice or more, here `(rv t)`, is replaced by a fresh variable, named after its type (`ys` for a list, `k` for a number). Hypotheses that bring in a variable the goal no longer has are dropped.
- **Near-miss conditions:** the condition of a near-miss, as a lemma under the clause's hypotheses.
- **The `:suggest` lemmas** of the checkpoint report.

A lemma's variables get their types by inference. The theorem's own variables keep theirs, and a type left open becomes a type variable. An equation is oriented for a rule: a call of a def on the left, and of two calls the larger.

Each candidate is then verified, and only verified edits are printed:

1. It must pass 2,000 tests.
2. A scratch copy of the file gets the lemma as a `defthm` before the theorem, and goes through the ordinary check. The lemma must prove there on its own.
3. The edit counts only if the theorem then proves, and mm0-c accepts the file up to it.

A lemma that proves but leaves the theorem open is kept. The checkpoints of that run give the candidates for a second lemma, and the edit is then `(lemmas (defthm ...) (defthm ...))`. In IsaPlanner's `(= (rev (filter p xs)) (filter p (rev xs)))`, the first lemma covers the step case where `(p h)` holds, and the second lemma the case where it does not.

The search is bounded: at most 12 candidates are proved, in a fixed order (`--budget N` changes the number). A check of a scratch copy that crashes or runs longer than 60 seconds counts as a failure. Apart from that time limit, the same file always gets the same advice. The advisor stops at the first verified edit. If it finds none, it prints `(advise NAME :tried N)`, where N is how many candidates got as far as a proof attempt. A theorem that proves prints `(advise NAME :proven)`, and one with a counterexample prints its `false` line and `(advise NAME :false)`. `--candidates` prints every candidate without verifying it, with the checkpoint it came from: `(candidates NAME (lemma (defthm ...) :from "Subgoal *1/1'" :by generalize) ...)`.

Hints are not proposed yet: other inductions, `:expand`, `:cases`, `:use` and disabling a rule.

## Feedback

The checker explains itself, so this guide doesn't have to. Read its output closely: it usually contains the next step.

### Stuck reports

When `auto` cannot close a goal, it prints one case that fails, after simplification:

```lisp
(stuck sorted-insert
  :code E021
  :where ((xs (cons h t)))
  :hyps ((not (O.le x h)) (sorted O xs))
  :goal (sorted O (cons h (insert O x t)))
  :blocked (((sorted O (cons h (insert O x t))) :waits-on (insert O x t) :because (variable t)))
  :near-misses ()
  :counterexample (none :tested 2000)
  :suggest ((cases t) (O.le h x)))
```

- **The case** is one the steps so far don't close on their own. Cases that the induction hypothesis or a rule closes are left out, so this is where to work.
- **`:where`** gives each value the case has taken apart as a pattern, with names for its fields, nested for records in a list: `((rs (cons (run count item) tail)))`. The hypotheses and goal use those names, so any term in them is valid Canon in that case. The names are the fields' own names unless the followed def's pattern names them. The constructor tests this implies, and `Nat` facts such as `(>= x 0)`, are left out.
- **`:blocked`** names each call that could not unfold, and why. When the goal is `false` (the hypotheses should contradict), these are the hypotheses' calls.
- **`:near-misses`** lists rules whose left side matched a term but whose condition failed, with the condition that failed. This is the usual sign that a hypothesis or lemma is missing.
- **When a proof runs out of steps**, the report says where they went instead: `:opened` names the defs opened most, with counts, and `:splits` the case splits made. A def opened hundreds of times, such as `(ht 348)`, usually wants a lemma about it at the shape the goal builds (the height of a rotated node). Rules that rewrite in a cycle are reported as `:looped` with `:rewrites`, what each last rewrote and to what.
- **`:counterexample`** is a search on the stuck goal with its hypotheses. Finding one means this route fails, though the property may still be true. Typically the induction hypothesis is too weak and a more general lemma is needed.
- **`:suggest`** lists fixes the checker has tested but not proven, best first. They are case splits on blocking variables (not on a value already split), a split on a Bool call in a near-miss condition that no hypothesis decides, such as `(cases (in x t))`, near-miss conditions to prove, and candidate lemmas. For a call blocked on a def that tests its argument with `if`, such as `(repeat (+ 1 n) x)`, a candidate is the equation for one step of it, `(= (repeat (+ 1 n) x) (cons x (repeat n x)))`. A candidate lemma comes from generalizing the stuck term, or the induction hypothesis's call, as `(implies (sorted O ys) (sorted O (insert O h ys)))` for `(sorted O (insert O h (isort O t)))`. When a near-miss condition differs from a hypothesis in one term, the candidate is the equation between the two, such as `(= (app xs nil) xs)`. A candidate is kept only if it survives 2,000 test cases and says something (a conclusion `(= t t)` does not), for example `(lemma (= (len (rev x)) (len x)) :tested 2000)`. Proving a suggestion is still your job.

### Queries

`canon ask FILE 'QUERY'` lets you probe before writing a proof:

| Query | Answer |
| --- | --- |
| `(eval term)` | The value. |
| `(simp term)` | The normal form, plus the rules used (without hints: definitions, built-in facts and the rules of the file's `defthm`s, Theorems). |
| `(test prop-or-term)` | Pass, or a shrunk counterexample. |
| `(plan prop)` | The induction `(induct)` would choose, and each case: its pattern (with `:where` for nested matches), the induction hypotheses at the def's actual recursive calls, and the goal. |
| `(rules f)` | Every definition and property that rewrites calls of `f`. |

### Codes and the gate

Every error and warning has a stable code, and `canon explain E021` prints a short page with a minimal example and the usual fixes. On success, the gate also warns about hints that were never used and proofs slower than 1 second.

## Checking the Spec

A proof is only as good as the spec it proves. `canon audit SPEC.canon` tells whoever writes the spec where it is weak. It runs five checks:

| Check | Flags |
| --- | --- |
| Vacuity | A property whose hypotheses were never true in testing, or whose interface has no witness impl, so it says nothing. |
| Independence | A property that still passes when the code's functions are replaced by random ones, so it doesn't constrain the code. |
| Mutation | A small change to the code that still meets the whole spec. Mutations include a flipped comparison, a branch returning a different value, a dropped recursive call, an off-by-one constant and swapped arguments. |
| Coverage | A def reachable from `main` that no property mentions, directly or through another def. |
| Unverified IO | Every `IO` def, since none of them are verified, and (once `do` blocks exist) each place a `do` block computes a pure value and never uses it. Keep `IO` thin: put the logic in a pure function the spec covers, such as `(step state input)`. |

Suppose `SPEC.canon` stated only `isort-sorted`. The audit would print:

```lisp
(survivor isort :code A003
  :mutant (replace-branch (cons h t) nil)
  :differs-on ((xs (list 0)) :original (list 0) :mutant nil)
  :passes (isort-sorted))
```

That is, a sort that always returns the empty list meets the spec, and `isort-count` is missing. An audit that finds nothing prints the bare `(audit SPEC.canon)`.

The code the audit checks is every `.canon` file in the spec's directory that imports `SPEC.canon` and holds no `defproof`, so helpers in `PROOF.canon` are not mutated. A mutant counts as a survivor only if it differs from the code on an input the spec is about: when every property calling a def on its own parameters has a hypothesis, such as `(bst t)` for `(member x t)`, a difference on an input that violates all of them is behaviour the spec leaves open. Agents should run the audit too. They may not edit `SPEC.canon`, so they report survivors to the human with a proposed property.

Testing an interface parameter uses every `defimpl` in scope, plus small lawful models: all relations on 2 or 3 elements that satisfy the interface's properties. Random functions would almost never satisfy properties like `total` and `trans`, so testing with them would skip nearly every case.

## Project and Gate

| File | Written by | Holds |
| --- | --- | --- |
| `SPEC.canon` | the human | The public types and interfaces, a `(declare name ((param Type) ...) ReturnType)` for each function the agent must write, the predicates the spec needs, and the properties. It imports nothing the agent writes, so it type-checks before any code exists. The agent never edits it. |
| code files | the agent | Import `SPEC.canon` and define each declared function with exactly the declared signature, plus any private types and helpers. They may not redefine a type from `SPEC.canon`. |
| `PROOF.canon` | the agent | Imports the spec and the code. A `defproof` for each property, plus any lemmas, each a `defprop` with its own `defproof`. |

`canon check PROOF.canon` tests every open property, checks every proof, and prints the status of each item, with what each proof used:

```lisp
(gate PROOF.canon
  (proven isort-sorted :uses (sorted-insert))
  (proven isort-count :uses (count-insert))
  (open range.measure.1 :code E030)
  (blocked range-len :waits-on (range.measure.1))
  (false rev-append :counterexample ((xs (list 0)) (ys (list 1))))
  SPEC-OPEN)
```

The items are the spec's properties, the lemmas, termination obligations and impl obligations. The statuses are `proven`, `open`, `false`, `blocked` (it waits on a def that is not yet admitted, or a property it cites that is not yet proven, named in `:waits-on`) and `vacuous-risk` (its interface has no proven witness). SPEC-PROVEN requires every item to be `proven`. A property with no `defproof`, or a proof containing `?` or `todo`, is open. Circular citations are rejected and the cycle is printed. There are no axioms outside Base, and `IO` defs and foreign code cannot appear in properties.

`--verdict` checks everything again with a separate small kernel. The elaborator does all the work that needs types or templates, so the kernel sees only concrete first-order terms:

- **Types become hypotheses.** The kernel is untyped, like ACL2's. Each parameter's type becomes a predicate hypothesis, such as `(list-of-nat xs)`. It reaches the parts of a value as a case takes it apart: in `(List Run)`, each run's `count` is known to be a `Nat`.
- **Interface functions and function parameters are uninterpreted symbols** in generic proofs, with the interface's properties as hypotheses. That is ordinary first-order logic, so no functional-instantiation rule is needed.
- **Uses at concrete impls and lambdas are replayed** by the elaborator with the instance substituted. `PROOF.cert` contains only concrete replays.
- **Integer arithmetic is the expensive part.** Each `arith` step's certificate is a tree of case splits (x ≤ k or x ≥ k+1), with integer rounding cuts and, at each leaf, a nonnegative linear combination of hypotheses that sums to a contradiction.

The kernel's rules are equality, instantiation, definition equations, constructor facts, induction, Bool reasoning, and the three arithmetic steps just named. The design target is about 1,500 lines, a third of it bignum and linear arithmetic, with a machine-checked soundness proof as Milawa had. `-o PROOF.cert` writes the expanded proof, in the same s-expression syntax.

## Worked Example: Generic Insertion Sort

`SPEC.canon` is the human's. It declares the one function the agent must write, so it type-checks before any code exists. `Order` and its witness `NatOrder` come from Base.

```lisp
(declare isort ((O (Order T)) (xs (List T))) (List T))

(defun sorted ((O (Order T)) (xs (List T))) Bool
  (match xs
    ((cons a (cons b t)) (and (O.le a b) (sorted O (cons b t))))
    (_ true)))

(defun count ((x T) (xs (List T))) Nat
  (match xs
    (nil 0)
    ((cons h t) (+ (if (= h x) 1 0) (count x t)))))

(defprop isort-sorted ((O (Order T)) (xs (List T)))
  (sorted O (isort O xs)))

(defprop isort-count ((O (Order T)) (x T) (xs (List T)))
  (= (count x (isort O xs)) (count x xs)))
```

`sort.canon` is the agent's code. `insert` is a private helper, so the spec says nothing about it:

```lisp
(import "SPEC.canon")

(defun insert ((O (Order T)) (x T) (xs (List T))) (List T)
  (match xs
    (nil (list x))
    ((cons h t) (if (O.le x h) (cons x xs) (cons h (insert O x t))))))

(defun isort ((O (Order T)) (xs (List T))) (List T)
  (match xs
    (nil nil)
    ((cons h t) (insert O h (isort O t)))))
```

`PROOF.canon` is the agent's:

```lisp
(import "SPEC.canon")
(import "sort.canon")

(defprop count-insert ((O (Order T)) (x T) (y T) (xs (List T)))
  (= (count x (insert O y xs)) (count x (cons y xs))))
(defproof count-insert (induct))

(defprop sorted-insert ((O (Order T)) (x T) (xs (List T)))
  (implies (sorted O xs) (sorted O (insert O x xs))))
(defproof sorted-insert
  (induct (insert O x xs)
    (case (cons h t) :if (not (O.le x h))
      (have (O.le h x) (use (O.total x h)))
      (cases t))))

(defproof isort-sorted (use sorted-insert) (induct))
(defproof isort-count (use count-insert) (induct))
```

How the agent got there:

1. `(induct)` on `isort-sorted` got stuck on `(sorted O (insert O h (isort O t)))`. `:suggest` offered the generalized lemma `sorted-insert`, which survived testing.
2. `(induct)` on `sorted-insert` got stuck in the case shown under Feedback, and `:suggest` offered `(cases t)`. Both cases of `t` then still needed `(O.le h x)`, which `:suggest` listed as a fact to prove from `O.total`.
3. `isort-count` went the same way through `count-insert`, which `(induct)` proves outright.

Nothing mentions a concrete ordering, so `(isort NatOrder xs)` gets both properties for free.

## Workflow

1. Write the code. Run `canon check PROOF.canon`, which tests the spec before proving it, until nothing is `false`. If a property is false and the code looks right, report the counterexample.
2. Run `canon audit SPEC.canon` and report any survivors.
3. Give each open property `(defproof name (induct))`, or `(defproof name)` if nothing in it recurses.
4. When a proof is stuck, read the report: `:suggest` first, then `:near-misses`, then `:blocked`. Test any lemma with `(test ...)` before proving it.
5. Orient lemmas toward simpler terms, with the complicated side on the left. Prefer several small lemmas that `(induct)` proves outright to one long proof.
6. Finish when the gate prints SPEC-PROVEN, then run `--verdict`.

**Larger programs.** A program of a few hundred lines needs lemmas in layers, as in any prover:
- Write helpers (node builders, rotations, rebalancing) as ordinary non-recursive defs. Don't restructure code to suit the prover.
- Prove each fact about a helper once, at the helper, such as `(= (to-list (bal l k v r)) (append (to-list l) (cons (entry k v) (to-list r))))`, then cite it where the recursive operations call the helper.
- Prove an invariant through a simpler view of the data where one exists: a search tree is one whose `to-list` is sorted, so facts about lists carry over.
- An inequality lemma, such as a height bound, is an arithmetic fact wherever it is cited, its conditions closed by `auto`.
- Work on one lemma at a time with `--only`, and run the whole gate at the end.

More in subguides, via `canon guide TOPIC` (the files in `guides/`). Only `base` describes the tool as it is. The others are **planned** features: their pages are designs, and the forms they describe are errors today.

| Topic | Status | Covers |
| --- | --- | --- |
| `base` | implemented | The standard library's signatures and properties. |
| `io` | planned | `IO` actions and `do` blocks, files, sockets, processes, concurrency; `extern` (foreign code, which must return `IO`). Today: `print` only. |
| `arrays` | planned | Single-owner arrays with in-place writes, and the properties relating them to lists. |
| `par` | planned | Parallel calls `(par a b)`, which the logic sees as a pair, and balancing work. |
| `ints` | planned | `U8`, `U32` and `U64` with wraparound, and conversions. |
