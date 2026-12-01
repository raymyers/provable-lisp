# Program-sized trial: an AVL store, Canon against ACL2, 2026-11-27

**Question:** on a program-sized spec, how does a fresh agent fare in Canon compared with one in ACL2?

**Spec** (`SPEC.canon`; `acl2/SPEC.lisp`, `RUN.lisp`, `PROPS.lisp` state the same in ACL2): a key-value store as an AVL tree with stored heights, against a model (a list of entries sorted by key). The agent writes `get`, `put`, `del`, `to-list` and `from-list`. There are 12 properties: the tree agrees with the model under `get`, `put` and `del`; `put` and `del` keep it a search tree and balanced; `to-list` is sorted; `from-list` keeps its entries and builds a balanced search tree; and a run of commands answers as the model does. A reference implementation passed every property's tests, and the audit found no vacuous property.

**Setup:**
- Each agent was fresh, in a folder outside the repository, with a budget of 80 gate runs ("checks").
- The Canon agent had only the guide and the binary (commit 7cd1cbd1 plus the uncommitted friction fixes); its free tools were `ask`, `explain` and `audit`.
- The ACL2 agent had ACL2 8.6 with the community books; free ACL2 sessions served it as `ask` does in Canon. It knew ACL2 from training, where the Canon agent knew only the guide.
- `acl2/check.sh` is the ACL2 gate. It confirms each theorem with exactly its statement, by `:by`, and rejects `skip-proofs`, `defaxiom` and trust tags.

## Result

| | Canon | ACL2 |
| --- | --- | --- |
| Proven | 11 of 12 (`from-list-entries` open) | 12 of 12 |
| Gate runs | 44 (about 17 of them experiments) | 1 (experiments ran in free sessions) |
| Wall time | 72 minutes | 12 minutes |
| Code / proof lines | 154 / 579 | 85 / 399 |
| Lemmas | 88 | 64 |
| Gate time | 14 s | 4 s |
| Books used | none (none exist) | none |

Both results were rechecked outside the agents' runs, and the specs are unchanged. Gate runs are not comparable: the ACL2 agent developed every lemma in free sessions and ran the gate once.

**ACL2 won this trial clearly.** The ACL2 agent used its own lemma style (`:linear` rules for height bounds, `bst` ⟺ sorted in-order list) and ACL2's automation (induction, rewriting with its rules). Its only fight was controlling expansion (disabling `bal`).

## What the Canon run found

The spec's size exposed prover gaps that the small specs never reached. Several made the agent bend its code to the prover:

1. **Record eta is unprovable.** `(= (entry (ekey e) (evl e)) e)` is stuck at `(= (entry key val) (cons entry (cdr (entry key val))))`, even after `(cases e)`: the prover does not reduce `cdr` of the constructor's encoding. This alone left `from-list-entries` open. Minimal repro: three lines with `deftype Entry`.
2. **Rules fail silently on terms that take apart a sub-subtree of a recursive result**, as a double rotation does. The only sign was `:near-misses ((to-list-bal true))`: a near-miss whose failed condition is `true`. Finding the cause took about 12 checks.
3. **Code workarounds:** the agent added dead recursive branches to `height`, `rotr`, `bal` and others so that the prover would keep them closed. `addmin` takes a whole `Entry` to avoid destructuring one. The audit's 13 survivors are those branches.
4. **Reports print the kernel's encoding:**
   - `(avl (cons h (cons rl (cons rk (cons rv rr)))))`;
   - `(mk false k v r)` for `tip`;
   - `(car (bin ..))`;
   - a goal that prints as reflexive, `(= (cons (entry k v) rest) (cons (entry k v) rest))`, left open.
5. **Inequality rules**, such as `(<= (ht r) (ht (rotl l k v r)))`, never fired as arithmetic facts, with no near-miss. Citing instances worked.
6. **An `if` in a hypothesis is opaque to the arithmetic** until it is split.
7. **Names in nested case patterns are ignored:** `(case (cons (entry kk vv) tl) ..)` reports `key val tail`, with no warning.
8. **Other friction:**
   - An instance shows as `false` among the hypotheses without closing the goal.
   - Status `open .. :code E020` appears where `blocked` was meant.
   - `(simp TERM hints)` ignores the hints.
   - `test` passed a false lemma whose hypotheses were rarely true.
   - The guide doesn't say that constructors have no field accessors.

## What it means

On small pure specs (the earlier trials and IsaPlanner), fresh agents in Canon succeeded quickly. On a program-sized one, ACL2's maturity shows. Its rewriter, its linear rules and its type reasoning carried the agent, while Canon's prover got in the agent's way in at least five separate places. None of these are design limits of design B; they are gaps in the prover and its reports, and each has a concrete repro in `canon/LOG.md`. The trial is the benchmark to rerun once they are fixed.

## After the fixes

The gaps numbered 1, 2, 4 and 5 above are fixed (rust/PORT.md lists how). The Canon agent's own files, unchanged, now prove all 12 with the kernel's verdict. That is a rerun of its finished proof, not a new trial: its code still carries the workarounds of item 3, and its 44 checks and 72 minutes stand. The fair comparison is a fresh agent on the fixed binary.

## Rerun with a fresh agent (`rerun/`)

After the fixes above and the helper-heavy work (commits 4ce5b68d, 959a792d, 0bf8af8d: lazy helpers, IF lifting, memo, `--only`, step-limit reports, the guide's larger-programs advice), a fresh Canon agent took the same spec under the same rules.

| | Canon, first run | Canon, rerun | ACL2 |
| --- | --- | --- | --- |
| Proven | 11 of 12 | 12 of 12, kernel verdict | 12 of 12 |
| Wall time | 72 min | 52 min | 12 min |
| Checks | 44 | 67 logged (and `--only` runs among them) | 1 (plus free sessions) |
| Code / proof lines | 154 / 579 | 180 / 433 | 85 / 399 |

The agent was stopped at its budget's end without its final report; its files, as last written, reach SPEC-PROVEN with mm0-c's verdict (after a one-line fix: the helper type lemmas named their variables after Canon parameters such as `mk-l`, which are not MM0 identifiers). Its log is `rerun/LOG.md`.

**Where the time went:** checks 1 to 51, about 38 minutes, went on type facts again: a recursive def that calls `bal` or a rotation on its recursive result lost its result type, so every rule about such a call failed silently. The agent restructured the code (fake recursion, opaque helpers, accessor defs instead of nested patterns) to get through, against the guide's new advice. The open difficulties are listed in `notes/canon-prover-difficulties.md`.

**Note (2026-12-01):** `get` became a built-in form (field access, ADR 0009), so the store's `get` is renamed `lookup` in this trial's `.canon` files. The logs keep the original name.
