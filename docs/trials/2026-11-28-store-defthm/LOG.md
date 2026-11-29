# Log

Design: AVL with stored heights (height/node/rot-r/rot-l/bal), del via join = bal l (min-key r) (min-val r) (del-min r),
from-list = foldr of push-min (insert as leftmost, rebalance), so to-list (from-list m) = m for any m.
Proof plan: every search-tree fact goes through the list (all-lt/all-gt -> keys-lt/keys-gt of to-list,
sorted-keys of an append split at an entry); every AVL fact is a combined invariant (avl + height bounds),
with bal/join heights given as an `if` over an opaque disabled Bool (bal-tall, join-tall) so linear arithmetic sees the bounds.
All lemmas developed with free `bin/canon check scratch.canon` / `--only` runs.

## Checks
1. First ./check with all 12 required theorems and 67 lemmas: PROVEN (`(require REQUIRED.canon store.canon PROVEN)`).

## Where the prover / guide got in the way
- Transitivity of key bounds: `(defthm sorted-above-split ...)` stuck at `Subgoal *1/2'` with hyps
  `(keys-gt rest k) (not (keys-gt rest b)) (< b k)` and `:goal false`; a transitivity rule has a free variable (W003),
  and :use cannot name case variables. Fixed by a bounded predicate `sorted-above` (transitivity becomes arithmetic),
  a general lemma with :rule-classes nil used at Goal, and stating sorted-keys-cons redundantly
  `(and (sorted-keys rest) (sorted-above rest k))` to dodge free variables.
- No backchaining: `avl-node` as an implication left near-miss
  `(avl-node (and (avl (node l k v l2)) ...))` on nested nodes; restated as an equation `(= (avl (node ..)) (and ..))`.
- W002 everywhere: rot/bal lemmas did not fire until node, rot-r, rot-l, bal were disabled after their lemmas
  (to-list-bal ran out of steps: `:steps 110000 ... :splits 0`).
- An equality hypothesis `(= (ht l) (+ 2 (ht r)))` in avl-rot-r/l left `(ht (bin ...))` unopened in hyps and
  arithmetic failed (`:goal false` with consistent-looking hyps); writing the same as two inequalities proved it.
- No :linear rules: height bounds cannot be used as rules, hence the `if (bal-tall ...)` trick for ht-bal / ht-join.
- A rule with a `cons` left side (`(cons (entry (min-key t) (min-val t)) (to-list (del-min t)))`) never fertilized;
  replaced by `to-list (del-min t) = etail (to-list t)` and `entry (min-key t) (min-val t) = ehead (to-list t)`,
  with ehead/etail disabled (enabled, etail split on `(to-list l2)` into head/tail and then append-assoc did not fire,
  leaving `(= (append (append tail ...) ...) (append tail ...))` open). append-assoc made generic `(List A)` on the way.
- Code bent for the prover: none in get/put/del/to-list/from-list beyond splitting join and the rotations into
  separate non-recursive defs (as the guide suggests).
