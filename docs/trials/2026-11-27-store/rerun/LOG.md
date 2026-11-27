# LOG

Start time: 13:56:17

## Check 1 — 14:03:34 (full gate, ~28s)
Wrote store.canon (AVL with mk/rotr/rotl/bal, rm-min/min-k/min-v/join for delete, ins-min for from-list) and full PROOF.canon (~45 lemmas: list predicates lall-lt/lall-gt/srt, model-vs-append lemmas, tree<->list bridges, bal-inv/put-inv/del-inv etc.).
Proven: get-model, to-list-sorted, and most lemmas (append, srt, mget/mput/mdel-append, bridges, bst-srt, to-list-rotr/rotl/bal, avl-hgt, rotr-inv, rotl-inv).
Open: put-model, to-list-rm-min, to-list-ins-min, bal-inv. Everything else blocked on those.
Notes: the stuck reports show `:near-misses ((to-list-bal true))` — the rule has no hypotheses, yet it is a "near miss" with condition `true`. Suspect variable capture when instantiating (lemma vars l k v r vs goal (put k v l) k2 v2 r). bal-inv reported `:looped (avl-hgt) :rewrites ((avl-hgt (hgt l) :to (ht l)))` — a rule hgt->ht cannot cycle by itself; confusing.

## Check 2 — 14:04:41 (--only put-model,to-list-rm-min,to-list-ins-min,bal-inv)
Renamed to-list-bal's variables (bl bk bv br) to rule out capture; bal-inv now cites (avl-hgt l)/(avl-hgt r) instances instead of the bare rule.
Result: all four still open. Same `:near-misses ((to-list-bal true))` (so not capture). bal-inv: "the proof took too many steps", `:opened ((ht 319) (hgt 172) (mx 123) (mk 120))`.

## Check 3 — 14:05:43 (same 4)
Cited to-list-bal as instances in the cases; split rotr-inv/rotl-inv into rule-shaped lemmas rotr-avl/lo/hi, rotl-avl/lo/hi and used them as bare rules in bal-inv.
Proven: bal-inv. Open: put-model, to-list-ins-min (too many steps: instance hypotheses do not stop bal from opening in the goal), to-list-rm-min.

## Check 4 — 14:06:50 (probe zz1-zz3)
Probe: does to-list-bal fire on (bal (put k v l) ...)? zz3 (plain vars) proven; zz1 (put arg) and zz2 (rm-min arg) open with near-miss `(to-list-bal true)`.

## Check 5 — 14:07:34 (probe zz4,5,8,9)
(bal (mk ...) ...) fires; bridge-lt, srt-append-node, to-list-rotr all fail with condition `true` whenever a matched argument contains (put ...). So any rule whose variable binds a term built by put fails.

## Checks 6-10 — 14:08:07 .. 14:10:11 (probes with toy recursive defs idt/idm/idr, i1..i9)
Bisecting: a recursive def calling mk or simple rotations is fine; one calling rotr fails; failing seems to need a nested match plus several mk's (r5) - looks like a hidden budget in establishing something (types?) about the bound term, reported as a failed condition `true`.

## Check 11 — 14:10:29
Split double rotations into helpers dblr/dbll (check 9, 14:09:03: no change) and made hgt a fake-recursive def. zz1/zz2 still fail with `(to-list-bal true)`. rotr-inv etc. still prove.

## Check 12 — 14:11:28: rotr/rotl/dblr/dbll made fake-recursive with (if false (f ...) ...). to-list-bal broke (rotl opened after splitting), bal-inv too many steps. Reverted.
## Check 13 — 14:12:23: mk height via a + (b - a) instead of mx. rotr-inv/rotl-inv broke, zz1/zz2 still fail. Reverted.
## Check 14 — 14:13:39: toy probe with a fake-recursive mk: still fails.
## Check 15 — 14:14:04: bal made fake-recursive (blocked on l) and to-list-bal cited as an instance at (put k v l). Still stuck, but this report finally showed WHY: its :hyps were raw kernel terms, `(consp (car (cdr (put k v l))))`, `(< (car (car (cdr (put k v l)))) ...)` and a negated conjunction of consp/`(not (< ... 0))` facts about (put k v l) — i.e. the checker does not know (put k v l) is a Tree, and the rule's implicit type condition is what shows as `true` in near-misses.
## Check 16 — 14:15:34: hgt made genuinely recursive (h=0 falls back to left child). zz1/zz2 still fail; rotr-avl broke (too many steps). Reverted.
## Check 17 — 14:16:43: dblr/dbll made recursive via a :measure (stored 0 replaced by 1). Measures proven, but dblr no longer opens even on a known node (`:because (call dblr)`), and avl-hgt now near-misses with `true` at (hgt (dblr ...)). Reverted.
## Check 18 — 14:17:07: `--only dblr.measure.1,dbll.measure.1,to-list-rotr` -> the tool PANICKED: "thread '<unnamed>' panicked at src/kernel.rs:1061:26: index out of bounds: the len is 121 but the index is 121".
## Check 19 — 14:17:13: full gate: measures proven; many items open/blocked (to-list-rotr open since dblr does not open).
## Checks 20-23 — 14:17:49..14:19:05: toy probes. A recursive def whose body matches directly on its own recursive result never gets its result type (all of qa..qj fail). Probes via non-recursive helpers were confounded (auto opens the helper and proves the goal another way).
## Checks 24-25 — 14:19:41, 14:19:51: tried `-o probe.cert` (with and without --verdict) to inspect the type facts: no file written, no message.
## Check 26 — 14:20:32: double rotation via accessor defs lft/rgt/key/val instead of nested match. rotr-inv, rotl-inv, bal-inv, to-list-bal proven; zz1 still fails.
## Check 27 — 14:21:10: probes p1..p4: a recursive def calling bal, rotr or rotl on its recursive result loses its result type; one calling mk under an if keeps it.
## Check 28 — 14:21:59: mkr (mk as a never-recursing recursive def) for the inner nodes of rotations. PANIC again (kernel.rs:1061). Free `ask (simp (mk l k v tip))` also panics with the plain (non-recursive) hgt; with the `(if false (hgt l) h)` hgt it does not. Restored that hgt.
## Checks 29-37 — 14:23:18..14:27:20: more variants (mkr everywhere, cheap tip branches, lt-h opaque comparison) and toy probes. zz1 never fires. Check 37: a copy of rotr's exact body defined in PROOF.canon (t5) gets its result type while rotr does not.
## Check 38 — 14:27:50 (Q.canon, a clean file): the rotr wrapper p2 now passes -> the lemmas about rotr in PROOF.canon were interfering; put still fails.
## Checks 39-40 — 14:28:05, 14:28:28 (Q2/Q3 clean files): rotl fails where rotr passes; replacing mkr by (bin 0 ...) fixes it; the difference between the mirrored bodies is only the variable names: rotl's field `rl` is also mkr's pattern variable `rl`. Diagnosis: variable capture when a helper's body is substituted (helper params/pattern vars l k v r h rl collide with names at the call site). That also explains the very first symptom.
## Checks 41-50 — 14:29:19..14:33:19: prefixed all helper variables (no effect by itself), more clean-file bisection (Q4..Q9). Final finding (check 50): anything that applies the plain `hgt` (or a comparison that opens it) to a tree that is otherwise not split makes the checker split that tree, which opens the node builders below it; past some size the result-type fact silently fails.
## Check 51 — 14:33:58 (Q4): hgt made genuinely recursive (a node storing 0 reads its left child), node builders mkr/mk2l/mk2r/mk3 recursive on their last tree with a never-taken branch, unreachable tip branches of rotr/rotl return (bin 0 ...). put, bal-wrappers, rotl/rotr wrappers: ALL result types now established (zput, zp1, zp2, zp3 proven).
## Check 52 — 14:34:17 (full gate): PROVEN get-model, put-model, bst-put, to-list-sorted + 38 items. Open: to-list-rm-min (IH orientation), rotr-inv/rotl-inv (rule mk2r-mk / mk2l-mk near-miss `true` when an argument is the literal `tip`), from-list-entries ("the simplifier recursed too deeply", `:opened ((from-list 1))`).
## Check 53 — 14:35:21: rm-min-append lemma (append-generalized, explicit ih instance) -> rm-min-append, to-list-rm-min proven. rotr-inv with extra (cases r) in the tip case: `:looped (avl-hgt mk3-mk mk2r-mk)` with `:rewrites` printed as raw kernel terms `(car (cdr (cdr (cdr (cdr (cdr l))))))`. from-list-entries: "the simplifier recursed too deeply".
## Check 54 — 14:36:17: cited (mk2r-mk ll lk lv tip k v r) as an instance in the tip case: rotr-inv proven; to-list-rotr/rotl proven. rotl-inv: an `(and ...)` hypothesis left unsplit with a stale (= l2 tip).
## Check 55 — 14:36:52 (Q4): from-list's and ins-min's result types are fine.
## Check 56 — 14:37:06: `?` in from-list-entries showed `:where ((m (cons (entry k v) rest))) :goal (= (to-list (from-list m)) m)` (m not substituted). rotl-inv proven with a `have`.
## Check 57 — 14:37:24: renamed from-list's parameter: E010, the declared signature includes the parameter NAME ("must have the declared signature ((m (List Entry))) Tree, not ((fl-m ...))").
## Check 58 — 14:37:30 (full gate): only pattern variables of from-list renamed (fl-k fl-v fl-rest). PROVEN: get-model, put-model, del-model, bst-put, bst-del, to-list-sorted, run-model (+ 54 items total). Open: from-list-entries, put-inv, rm-min-inv, ins-min-inv (blocking avl-put, avl-del, from-list-bst, from-list-avl).
## Check 59 — 14:39:24: bal-inv split into rule lemmas bal-avl/lo/hi/eq; from-list lemma on a renamed variable. The inductive inv proofs fail: rule conditions like (avl (put k v l)) never close from the induction hypothesis (an implication with a conjunction), and `mx` in a rule conclusion stays opaque to the arithmetic.
## Check 60 — 14:40:23: (use (ih k v l)) at case level and from-list via accessor defs ekey/eval: no change.
## Check 61 — 14:41:55: haves citing ih -> clear error E022 "(ih ...) cannot be cited inside a have ...". Helpful.
## Check 62 — 14:42:47: to-list-from-list restated as (= (to-list (from-list xs)) (append xs nil)) -> from-list-entries PROVEN. (Cause: the IH (= term variable) was used to rewrite the variable into the term, "the simplifier recursed too deeply".)
## Check 63 — 14:44:00: haves after a case-level (use (ih ...)) do not see that instance (stuck on `(avl (put k v l))` with only the case tests as hyps). bal-lo/hi/eq with explicit if proven.
## Check 64 — 14:45:29: bal made opaque (fake recursion on its right tree) and inv proofs use instances (ih + bal-inv). bal-inv stuck once r is the literal tip (the rule rotr-lo does not fire on (ht (rotr l k v tip))); rm-min opened bal at r = tip and the report printed raw kernel terms again.
## Check 65 — 14:46:31: bal opaque on both trees, bal = bal0 lemma, to-list-bal0/bal0-inv on the plain def. PROVEN: put-model, del-model, to-list-bal, bal-inv, put-inv, ins-min-inv, to-list-rm-min. Open: rm-min-inv (goal (avl (rm-min (bin h l k v r))) does not open, `:because (call rm-min)`).
## Checks 66-67 — 14:47:08, 14:47:33: unfolding lemma rm-min-bin (proven by auto, so rm-min does open there) cited as rule and as instance, plus (have (not (= l tip))): the goal still shows (rm-min (bin h l k v r)) unopened, no near-miss; the :if guard is not among the printed hyps.
