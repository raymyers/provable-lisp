# The store trial's requirements as `defthm`s, 2026-11-28

The input for the store trial's rerun in `defthm` form (plan 0003, M7.3), written by M8.2. Since M8 there is no `SPEC.canon`: what a trial requires is the trial checker's job, as `acl2/check.sh` does in ACL2 with `:by`.

- `REQUIRED.canon`: the 12 properties of `../2026-11-27-store/SPEC.canon` (the same as `../2026-11-27-store/acl2/PROPS.lisp`) as `defthm`s, with the types, the model functions and the command runner `run` they mention. It is not checked on its own: the statements mention the five functions the agent writes (`get`, `put`, `del`, `to-list`, `from-list`, listed with their signatures in its header), and `run` calls three of them.
- The check: `canon check store.canon --require REQUIRED.canon`. It passes when `store.canon`, with what it imports, is PROVEN with mm0-c's verdict, proves each of the 12 under its name with exactly its statement (compared elaborated, in `store.canon`'s scope), and has each `deftype` and `defun` of `REQUIRED.canon` as written there. It ends `(require REQUIRED.canon store.canon ... PROVEN)`.
- The agent copies the definitions of `REQUIRED.canon` into its file (or into a file it imports), defines the five functions before `run`, and states the 12 theorems after the lemmas they need. Hints and `:rule-classes` are free.

`test/require-store.test.mjs` (in the full gate) builds a file from `REQUIRED.canon` and the rerun agent's implementation (`../2026-11-27-store/rerun/store.canon`): every statement and definition matches; a file with 12 trivial theorems of the same names is PROVEN and rejected (`differs`, each); one with `from-list-avl` given a hypothesis is rejected for that one; one with `mget` changed is `definition-differs mget`. No proven `defthm` file of the store exists yet (that is M7.3); a passing check is shown on a small project in `test/spec/19-require.canon`.

## Result: the rerun with a fresh agent (M7.3), 2026-11-28

A fresh agent (no repository access, no earlier solutions) had a folder with only the guide (`cannon-lisp-core.md` as `GUIDE.md`), a frozen `canon` binary (built at 374fd09f), `REQUIRED.canon`, and `./check` (the gate: `canon check store.canon --require REQUIRED.canon`, counted, budget 80). Free, as ACL2's free sessions were: `canon check` on scratch files, `--only`, `ask`, `advise`, `explain`, `audit`. Its files are `store.canon` and `LOG.md` here; rechecked afterwards with the frozen binary and with the tip: `(require REQUIRED.canon store.canon PROVEN)`.

| | Canon, first run (2026-11-27) | Canon, rerun (2026-11-27) | **Canon, `defthm` (this run)** | ACL2 |
| --- | --- | --- | --- | --- |
| Proven | 11 of 12 | 12 of 12 | **12 of 12, mm0-c's verdict** | 12 of 12 |
| Gate runs | 44 | 67 | **1** | 1 |
| Wall time | 72 min | 52 min | **18 min** (the gate run at 17.5 min) | 12 min |
| Code / lemma lines | 154 / 579 | 180 / 433 | **85 / 279** (plus the 69 copied definitions) | 85 / 399 |
| Lemmas | 88 | ? | **67** (and 7 helper defs, 8 `in-theory` events) | 64 |
| Gate time | 14 s | ? | **20 s** | 4 s |

The agent bent none of the five functions for the prover (the rotations and `join` are separate non-recursive defs, as the guide advises). Where the prover got in its way (exact output in `LOG.md`), each a known gap of plan 0003:

1. Transitivity of key bounds: a rule with a variable only in a hypothesis is no rule (W003; free-variable matching, R3), and `:use` cannot name a case's variables (M3.5's rest); it wrote a bounded predicate instead.
2. No backchaining (H20/R2): an implication `avl-node` stayed a near-miss; restated as an equation.
3. W002: the rotation and `bal` rules fired only once their defs were disabled (before that, `to-list-bal` ran out of steps).
4. An equality hypothesis `(= (ht l) (+ 2 (ht r)))` defeated the arithmetic; two inequalities worked.
5. No `:linear` rules: height bounds went through an `if` over a disabled Boolean.
6. A rule with a `cons` left side never applied; restated with accessor defs, disabled.

**Note (2026-12-01):** `get` became a built-in form (field access, ADR 0009), so the store's `get` is renamed `lookup` in this trial's `.canon` files. The logs keep the original name.
