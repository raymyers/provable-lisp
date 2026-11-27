# LOG
Start time: 10:48:51

## Check 1 — 10:55:01
First full draft: store.canon (AVL with stored heights, bal/rotr/rotl, delmin/tmin/glue, from-list via addmin), PROOF.canon with ~50 lemmas (model via sorted lists, bst via bst = sorted-keys (to-list t), avl via *-inv conjunction lemmas).
Proven: get-model and 25 list/model lemmas. Open: to-list-bal, entry-eta, sorted-cons, rotr/rotl lemmas. False: bal-inv (my stray conjunct). Rest blocked.
Notes: to-list-bal stuck report was ~200 lines (auto split on every height match and unrolled to-list deep); `:near-misses ((append-assoc true))` was puzzling (append-assoc did not fire, condition "true"?). entry-eta stuck goal printed in kernel encoding: `(= (entry key val) (cons entry (cdr (entry key val))))`; `simp` and near-misses also print car/cdr/cons encodings, not Canon. Field accessors (`key`) don't exist (E002) — guide doesn't say. `:looped (height-ht)` for rotr lemmas with no further info. sorted-cons: my `(case (cons (entry k2 v2) rest) ...)` hints seemed not to apply (stuck report uses field names key/val/tail).

## Check 2 — 10:56:28
Changed: tmin -> tmink/tminv (no accessors), append-cons-assoc + to-list-rotr/rotl split out, height-ht cited as instances, bal-inv stray conjunct removed, `?` in sorted-cons.
Proven: as before (get-model + list lemmas, rot lo lemmas partly). Open: to-list-rotr/rotl (append-cons-assoc again shown as `:near-misses ((append-cons-assoc true))` — never fires), sorted-cons (?), rotr-avl "too many steps", rotl-avl, rotl-ht-hi.
Notes: stuck hyps for `cases`-based proofs show the property's hypothesis as an unsimplified blob `(and (avl l) (avl (bin h l2 k2 v2 r2)) (= (ht (bin h l2 k2 v2 r2)) (+ 2 (ht l))))` — seems hyps are not re-simplified after `cases` substitutes. `(simp (height x))` showed that `height` opens on a variable (non-recursive), causing huge splits; a dead recursive branch `(if false (height l) h)` is optimised away; `(if (= h 0) (height l) h)` makes it opaque (verified with simp, free).

## Check 3 — 10:59:37
Changed: height made opaque (live dead-ish recursive branch), instance-based assoc in to-list-rotr/rotl, sorted-head + sorted-cons, three variants of rotr-avl.
Result: to-list-rotr/rotl, rotr-avl and all variants: `:message "the proof took too many steps"`; sorted-cons stuck with the *same* report as check 1 although my `(case (cons (entry a w) rest) (use ...))` hint should close it — the case hint appears silently not to apply (no warning). rotl-avl/rotl-ht-hi still show the blob hypothesis.
Notes: "too many steps" gives no hint which step/split blew up.

## Check 4 — 11:01:40
Changed: reversed assoc rule (append-cons-assoc-l), sorted-cons variants, component-level rotation lemmas rot-single/rot-double/rotr-inv (+variants).
Proven: sorted-cons (v1 via sorted-head instance + cases), bst-sorted, to-list-sorted, rot-single, sorted-head. Open: to-list-rotr/rotl (one case lr=tip left: needs `append (append a (cons x nil)) c`), mput/mdel-sorted (my fault: cited the sorted-cons rule and its instance together — the instance got rewritten away), rot-double (my hypotheses were too weak — but `(test rot-double)` had PASSED 2000 tests, because random trees rarely satisfy avl), bal-inv error E020 (cited a removed lemma).
Notes: the gate printed `(open avl-put :code E020)` and `(open put-inv :code E020)` although their only problem was that bal-inv (which they cite) had an E020 error — misleading, expected `blocked`. `to-list-rotr-v2 :looped (append-cons-assoc)` — so the left-to-right assoc rule does fire, but loops; earlier `:near-misses ((append-cons-assoc true))` was misleading. Near-miss for rot-double usefully showed the failing avl-mk condition. Property hypotheses appear as one `(and ...)` blob in :hyps.

## Check 5 — 11:03:30
Changed: mput/mdel-sorted with instances only, rot-double hyps fixed, toy experiments (cases vs induct vs nested implies; instance vs goal), append-snoc.
Proven: rot-double, rotr-inv (component form!), all toys (so `cases` does re-simplify hyps; instance hyps match goals). Open: to-list-rotr/rotl `:looped (append-cons-assoc-l)`, mput/mdel-sorted (missing instance for the new value / tail), rotr-inv-v2/v3 (general l) too many steps.
Notes: `(simp TERM extra-args)` silently ignores hints — no way to probe a rule without a check.

## Check 6 — 11:08:39
Changed: rewrote to-list layer (tl-s1/tl-s2 mk-level shape lemmas), AVL layer as single-conclusion rule lemmas (rotr-c-*/rotl-c-* on parts, rotr-*/rotl-* general, bal-avl/lo/hi), *-inv proofs with explicit Bool `cases` on the rebalancing condition.
Proven: rotr-c-avl, tl-s1, tl-s2, rot-single-l, ... Open: to-list-rotr (weird case), rotr-c-lo/hi (too many steps), rotl-c-avl/lo/hi, rotr-avl, mput/mdel-sorted.
Notes: stuck reports print `tip` as `false` and some hyps in kernel encoding: `(avl (cons h (cons rl (cons rk (cons rv rr)))))`, `(mk false k v r)`, `(avl false)`; and a contradictory case with hyp `(= (bin h l2 k2 v2 r2) tip)` was left open. rotr-avl stuck shows `(cases l)` gave a case `(not (= l tip))` with l not destructured and `(avl (rotr l k v r))` "blocked ... because (variable l)" although rotr is non-recursive — a rule whose lhs mentions rotr seems to keep it from opening.

## Check 7 — 11:11:53
Changed: rotr-c/rotl-c variants with/without `cases`, general rot lemmas via instances, sorted-tail/intro, assoc toys.
Proven: rotr-c-lo/hi (with ht-mk + rot rules), toy-assoc, toy-assoc2 (assoc rule works on small goals), sorted-tail/intro. Open: rotl-c-* (hyp shown in kernel encoding `(avl (cons h (cons rl ...)))`, never opened), general rotr-*/rotl-lo too many steps, to-list-rotr (after tl-s2 fired, the resulting `(to-list (mk ...))` was "blocked ... because (call mk)" — mk is non-recursive but did not open), mput/mdel-sorted still.
Decision: restructure code: rotr/rotl split into layers rotr -> rotr1 -> rotr2 (each takes the parts as parameters), so each lemma needs one level of splitting and no constructor terms appear in lemma statements.

## Check 8 — 11:15:37
Changed: layered rotations in store.canon; to-list layer per layer (tl-rotr2/1, to-list-rotr, same for rotl); AVL layer per layer.
Proven: the whole to-list layer incl. to-list-bal, rotl1/rotr1 not yet (blocked). Open: put-model / to-list-addmin / to-list-delmin: `:near-misses ((to-list-bal true))` — an unconditional rule reported as near-miss with condition `true` on `(to-list (bal (put k v l) k2 v2 r))`; rotr2-avl/ht: hyps after the native split on lr shown as an unopened blob and evidently not used (`(= (ht (bin h l k2 v2 r2)) (+ 1 (ht r)))` never opened); mput/mdel-sorted: Bool equality instances `(sorted-cons ...)` don't yield their conjuncts; and in mdel k=k2 the hyps show `(sorted-keys (mdel k2 rest))` (so `(sorted-keys rest)` was derived for the ih) yet the goal `(sorted-keys rest)` stays open.

## Check 9 — 11:18:30
Variants of model/sorted/rotation proofs with instances. Nearly all "too many steps" or stuck; toy-tb (no induction!) showed the unconditional rule to-list-bal refuses to fire on `(to-list (bal (put k v l) k2 v2 r))` (`:near-misses ((to-list-bal true))`).
## Checks 10-17 — 11:20:44 .. 11:27:12 (experiments, toy lemmas only)
10: if inside a hypothesis is opaque: `(implies (= (+ 1 (if (< a b) b a)) 5) (<= a 4))` is NOT proven by auto; hyps are re-opened after `cases` (tx5/tx6 proven). Renaming rule variables does not help tx4.
11: `(cases (< a b))` makes the if-hypothesis usable (tx1 proven). Rules fail on ANY argument containing a call of put (even `(to-list (put k v l))` inside mlt-append); `(height (put ..))` with height-ht also near-miss `true`.
12-16: bisected which defs cause it: a recursive def whose body passes its recursive result as a *carried* argument to a helper that branches/matches on a *different* parameter (rotr2, rotl2, bal, ...) — then every rule fails on terms containing a call of that def. Helpers matching on the recursive result itself are fine.
17: accessor-based or double-match helpers still fail.
Decision: put/del/delmin/addmin pass the recursive result to `node`/`node-r`, which first takes that result apart and then calls bal (semantically identical). glue changed to `(if (= r tip) ...)`. Hypotheses with max-ifs get explicit Bool `cases`. sorted-keys handled through a lower-bounded `sge`.
Notes: the near-miss `(rule true)` output is the only symptom of this; nothing says why the rule did not apply. Very costly to diagnose (8 checks).

## Check 18 — 11:32:12
Full rewrite of PROOF.canon (layered rotations with Bool cases on max conditions, sge for sortedness, node wrappers).
Proven: rotr2/rotl2/rotr1/rotl1 lemmas, rotr-avl, rotl-avl, tl-* layer. Open: put-model/to-list-addmin still `:near-misses ((to-list-bal true))` (node wrapper did not help), delmin-app `:looped (append-cons-assoc)`, sk-sge-cons, rotr-lo/hi/rotl-lo/hi.
## Checks 19-21 — 11:34:02 .. 11:36:04 (experiments)
Refined the rule failure: a rule fails on terms containing a call of a recursive def f whose body (through helpers) takes apart a sub-subtree of f's recursive result (two levels deep: nested match or nested pattern); one level is fine (w2/w4 proven, w1/w3/w5/w6 open). Looks like result-type facts are derived only one constructor deep.
Decision: added `tcast` (identity, recursive, O(1) on real nodes) and the helpers take apart `(tcast x)`; lemma tcast-id.

## Checks 22-24 — 11:37:15 .. 11:38:59
22: tcast did not help (tx-put still fails). 23: bisect with tcast: even an explicit `(match (tcast (y l)) ... (match (tcast d) ...))` fails. 24: instances with put arguments also fail; the stuck report shows the instance hypothesis as the literal `false` in `:hyps ((mlt (to-list (put k v l)) b) false)` — and a `false` hypothesis does not even close the goal.
## Check 25 — ~11:40 (accidental: ran `./canon check store.canon` to see if the new defs are admitted)
New code: removed tcast/node; rotr, rotl, bal made recursive by a harmless call (a root with stored height 0 is re-rooted with height 1, measure `hz`), so their result-type facts are separate lemmas; measures rotr/rotl/bal.measure.1 proven.

## Check 26 — 11:41:53
Recursive rotr/rotl/bal with `(induct (rotr l k v r))` etc. Proven: mput/mdel-sorted (via sge), sk-sge... Open: everything using measure-based `induct` on rotr/bal: case hyps came out in kernel form, e.g. `:hyps ((not (consp (bin h ll lk lv lr))) ...)` — a contradiction that auto did not see; `(not (= (car (bin h ll lk lv lr)) 0))`.
## Check 27 — 11:42:41
Switched to `(cases l)`. Proven: rotr-avl/lo/hi, rotl-avl. Open: to-list-rotr/rotl: the compiled code turned my `(bin 1 ll lk lv lr)` into the kernel term `(cons 1 (cdr (bin h l2 k2 v2 r2)))`, which then never opens; rotl-lo/hi need a second Bool split (rotl1's test differs from the max test).
Fix: the dummy recursion is now on an extra Nat parameter n (always 0 at call sites): `(if (> n 0) (rotr l k v r 0) (match l ...))`.

## Check 28 — 11:44:11
n-parameter version. Proven: to-list-rotr/rotl/bal, rotl-lo/hi, bal-hi-l. Open: bal-* (rotr/rotl opened after `cases l`), put-model/to-list-addmin/delmin-app "too many steps" (no longer the `true` near-miss).
Found with `(simp (rotr l k v r 0))` (free): with n = 0 the recursive call simplifies away and the def opens on a variable l anyway — opacity needs a recursive call that survives.
Fix: h = 0 roots handled by an entry-preserving recursive call, e.g. rotr: `(mk (rotr ll lk lv lr) k v r)`; bal likewise; `(simp (rotr l k v r))` now stays closed.

## Check 29 — 11:46:50
Proven: bal-avl (Bool rule rotr-avl etc. work). Open: bal-lo/hi: arithmetic-fact rules `(<= (ht r) (ht (rotl l k v r)))` are never applied (no near-miss either); put-model etc. still `(to-list-bal true)`.
## Check 30 — 11:47:22
bal-* lemmas cite rotr-lo/hi, rotl-lo/hi as instances at (l k v r) instead of rules: all bal-* proven. Probes: rules still fail on terms with rotr, rotl, bal, bal1, put, addmin, delmin; fine for rotr1, rotr2 (non-recursive), mk.
## Check 31 — 11:48:03
Bisect: the failing piece is the double rotation's match on lr inside a recursive caller; making rotr2/rotl2 themselves recursive (entry-preserving call on a h=0 node) fixes it (ttrq proven).

## Check 32 — 11:48:34
Recursive rotr2/rotl2. Proven: get-model, put-model, del-model, bst-put, bst-del, to-list-sorted, all bal-*. Open: from-list-entries (stuck on the literally reflexive goal `(= (cons (entry key val) tail) (cons (entry key val) tail))`!), put-inv/delmin-inv/addmin-inv (arithmetic-fact rules about `(ht (bal ...))` again not applied), run-tree too many steps.
Next: bal facts as instances at the recursive-call arguments; run-tree by `(induct (run cs t))`; from-list-entries via `(induct (from-list m))` and a variant.

## Check 33 — 11:49:39
bal facts as instances: addmin-inv, addmin-avl, from-list-avl, run-tree (by `(induct (run cs t))`), run-model proven. put-inv/delmin-inv too many steps (14/7 instances); from-list-entries stuck on a goal that prints as reflexive.
## Checks 34-35 — 11:50:57, 11:52:09 (experiments)
Entry rebuilding: `(= (rbl m) m)` proven, but `(= (to-list (from-list m)) (rbl m))` stuck on `(= (cons (entry key val) (rbl tail)) (cons (entry key val) (rbl tail)))`: an entry built by instantiating a lemma at variables bound by a nested pattern (entry inside list) is not equal to the same-looking entry built by opening a def. Two terms that print identically are different, and the report gives no way to see why.
Fix: from-list passes the entry whole (`(addmin e (from-list rest))`), addmin takes an Entry; to-list-addmin: `(= (to-list (addmin e t)) (cons e (to-list t)))`. Fewer instances per case in put-inv/delmin-inv/del-inv/glue-inv.

## Check 36 — 11:53:27
to-list-addmin (entry passed whole) stuck on `(= (cons (entry key val) nil) (cons (entry key val) nil))` in the tip case: destructuring an Entry *variable* gives a term that prints like (entry key val) but is not equal to a freshly built one (no eta for entries).
## Check 37 — 11:55:03
grow/shrink lemmas (bal-grow-l/r, bal-shrink-l/r) proven; put-inv and avl-put proven with one instance + `(cases (< (ht l) (ht r)))`. tla3 (statement with explicit `(entry k v)`) proven; variants with a variable e all stuck. delmin-inv: ih not usable (hyp was `(and (avl t) (not (= t tip)))`).
Next: to-list-addmin stated at `(entry k v)`, from-list-entries by `(induct m)`; delmin-inv without the non-tip hypothesis (it holds for tip too).

## Checks 38-43 — 11:56:00 .. 11:59:51
38: everything proven except from-list-entries (and from-list-bst, which waited on it): avl-put, avl-del, delmin-inv, glue-inv, del-inv all proven.
39, 41, 43 (experiments): entry eta `(= (entry (ekey e) (evl e)) e)` cannot be proven in any form tried (auto, cases, instance of a proven `(= (rebuild e) e)`, an extra equality hyp); the goal is always `(= (entry key val) (cons entry (cdr (entry key val))))` — the prover does not reduce `cdr` of a constructor term it built itself. Also user names in nested case patterns `(cons (entry kk vv) tl)` are ignored (report shows key/val/tail) and the rule `(to-list (addmin (entry k v) t))` does not match the destructured head.
40: from-list-bst proven another way (to-list of from-list = m with each entry rebuilt from its fields; sortedness only looks at keys).
42: from-list-entries via entry-eta: blocked on entry-eta (open).

## Check 44 — 12:00:39 (final, --verdict)
Gate: all items proven except `(open entry-eta :code E021)` and `(blocked from-list-entries :waits-on (entry-eta))`; `(verdict PROOF.canon SPEC-OPEN)`.
Spec properties first proven: get-model #1, to-list-sorted #4, put-model/del-model/bst-put/bst-del #32, from-list-avl/run-model #33, avl-put #37, avl-del #38, from-list-bst #40; from-list-entries never.
Audit (free): 13 A003 survivors, all on internal helpers and all of the same kind (mutating the h = 0 branches or default values that no AVL/BST input reaches, e.g. `height` with `(replace-branch then 0)` on a tree with a stored height 0).
End time: 12:00:59. Total checks: 44 (one, #25, by accident on store.canon).

## Notes on the tool
Helped: `:where`/`:hyps` naming, `:near-misses` showing the failing condition, `(simp ...)` to see whether a def opens (free), `(test ...)`, W001 unused hints.
Misled/missing: near-miss `(rule true)` (real cause: rules/instances fail on terms with calls of defs whose result-type facts the prover couldn't derive — never reported); "too many steps" and `:looped` without detail; kernel encodings in reports (`(cons entry (cdr (entry key val)))`, `false` for tip, `(car (bin ...))`, `(not (consp (bin ...)))`); goals that print as reflexive but are open; an instance shown as `false` in hyps that did not close the goal; if-terms in hypotheses are opaque to arithmetic (undocumented); arithmetic-fact rules (inequality conclusions) never fired here; case-pattern names in nested patterns silently ignored; `(open X :code E020)` for items whose only problem was a dependency's error; `simp` silently ignores extra arguments; `(test P)` passes vacuous-in-practice hypotheses such as `avl` (my first rot-double was false yet passed 2000 tests).
