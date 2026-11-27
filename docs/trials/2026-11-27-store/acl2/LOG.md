# LOG

Start: 10:48:51

## Check 1 — 11:00:29
Changed: first full store.lisp (AVL with HT-computed heights in MK; BAL with single/double
rotations; delete replaces by min of right subtree; FROM-LIST folds a rightmost insert
SNOC-TREE that rebalances with BAL) and PROOF.lisp (all lemmas developed beforehand with
free ./acl2 runs).
Result: ALL-PROVEN (all 12 proven).

End: 11:00:45

Notes:
- What helped: building nodes with the computed HT (not a stored height) so AVL reasoning
  never needs "stored = computed" lemmas; proving BST <=> sorted in-order list, so bst-put,
  bst-del, to-list-sorted and from-list-bst all follow from the model theorems; building
  FROM-LIST by rightmost insertion so its AVL proof reuses the BAL lemmas (no log/size
  arithmetic).
- The height lemmas about BAL had to be stated without MAX (MAX is enabled and expands in
  goals): split into linear rules with conditional hypotheses (e.g. hr<=hl -> ht(bal)<=1+hl),
  which ACL2 relieves by linear arithmetic.
- Delete-at-root case (bal l min (del-min r)) needed its own linear lemmas instantiating
  ht-del-min via :use; the generic BAL linear rules did not chain through the
  (ht (del-min r)) bounds by themselves (first attempt ran away in nested inductions).
- Friction: a stray `cat > file` with no heredoc hung a shell; `timeout` is not on macOS.
