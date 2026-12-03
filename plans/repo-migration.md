# Repo migration: provable-lisp as its own repository

Goal: a fresh, non-fork GitHub repository for Provable Lisp whose history is
the cannon-lisp history (filtered out of this mm0 fork), with mm0 consumed
from upstream (`digama0/mm0`) through Cargo and the Nix flake instead of being
carried in the tree.

Decisions (2026-12-03):

- `cannon-lisp/` is renamed `provable-lisp/` — then promoted to the repo root
  (see step 3).
- `nqthm-repl/` is dropped.
- `advent-of-code-2026/` is kept, moved to `examples/advent-of-code-2026/`.
- New repo with filtered history (`git filter-repo`), not a rearrangement of
  this fork: it is a GitHub fork of `digama0/mm0`, and 1400 of its 1600
  commits are upstream's.
- mm0 is pinned to the fork point `0d414c0bfdaaeb7fea571895127abc1fa5a3d956`;
  this fork has no changes to any upstream mm0 directory.

What provable-lisp takes from this tree today, and where it will come from:

| Today | Used by | After |
|---|---|---|
| `mm0-rs/components/mm0b_parser`, `mm0_util` (path deps) | `rust/Cargo.toml` | Cargo git deps on `digama0/mm0` at the pinned rev |
| `mm0-rs` binary | `build.sh` (compiles `theories/acl2.mm1` → `acl2.mmb`), Pages CI | flake input / `cargo install --git … --rev …` |
| `mm0-c/main.c` | `build.sh` (emcc → `wasm/mm0c-web.*`) | flake input source path / `MM0C_SRC`, fetched at the rev in CI |
| `nqthm-repl/vendor-src` (CodeMirror bundle) | `web/build.sh`, Pages CI | moved into `provable-lisp/web/vendor-src` |
| `examples/{acl2,nqthm}*.mm0/.mm1` | nothing (copies; `theories/` is the source) | dropped, after reconciling `acl2.mm1`, which differs |

## 1. Prepare in this repo (on `waterfall`)

- [x] Commit pending work (`prover.rs`, `12-hardening.canon`) — 57e39ca7
- [ ] Move `nqthm-repl/vendor-src/` (`package.json`, `package-lock.json`,
      `codemirror-entry.js`) to `cannon-lisp/web/vendor-src/`; make
      `web/build.sh` build the bundle from there instead of copying
      `../../nqthm-repl/vendor/codemirror.js`
- [ ] Update the Pages workflow to run `npm ci && npm run build` in the new
      `vendor-src` and drop the `nqthm-repl/vendor-src/**` path trigger
- [ ] Reconcile `examples/acl2.mm1` with `cannon-lisp/theories/acl2.mm1` (they
      differ; keep anything only in the examples copy), then delete
      `examples/{acl2,nqthm}*` and `nqthm_examples.mm1`
- [ ] Repoint the remaining `nqthm-repl` mentions (README, `web/lessons.js`,
      `theories/nqthm.mm1`, `lessons/README.md`, ADRs 0001/0002/0006,
      `notes/imp-compiler-challenges.md`): as history, not as a sibling
      directory
- [ ] Delete `nqthm-repl/`
- [ ] Full build and tests pass (`build.sh`, `web/build.sh`, spec tests,
      `cargo test`)

## 2. Switch mm0 to an upstream dependency (still in this repo)

Doing this before the filter means the filtered repo builds from its first
checkout, and the change is tested while upstream's tree is still beside it.

- [ ] `rust/Cargo.toml`: `mm0b_parser` and `mm0_util` as
      `{ git = "https://github.com/digama0/mm0", rev = "0d414c0b…" }`
      (same features as now); check `Cargo.lock` and that no `[patch]` is needed
- [ ] `build.sh`: take the mm0-c source from `MM0C_SRC` (default: the flake's
      mm0 input, or a fetched checkout) instead of `../mm0-c/main.c`
- [ ] `flake.nix`: add `mm0 = { url = "github:digama0/mm0/<rev>"; flake = false; }`;
      build `mm0-rs` from `${mm0}/mm0-rs`; expose a dev shell with `mm0-rs`,
      emcc, node and `MM0C_SRC` set; drop packages for the rest of mm0
- [ ] Pages CI: `cargo install --git https://github.com/digama0/mm0 --rev <rev> mm0-rs`
      (or `nix build`), check out mm0 at the rev for `mm0-c`; drop the
      `mm0-rs/components/**` and `mm0-c/**` path triggers
- [ ] Build with the in-tree `mm0-rs/` and `mm0-c/` moved aside, to prove
      nothing still reaches them
- [ ] Commit

## 3. Rename and lay out (still in this repo)

- [ ] `git mv cannon-lisp provable-lisp`
- [ ] Update every `cannon-lisp` path: `.zed/tasks.json`, Pages workflow,
      `package.json`, `test/spec.mjs`, `web/library.js`,
      `rust/src/suggest.rs`, `editors/zed/{extension.toml,src/lib.rs,README.md}`,
      `editors/tree-sitter-provable-lisp/{grammar.js,package.json}`,
      `notes/debug-scripts/*.mjs`, READMEs, docs (ADRs and trial notes keep
      the old name where they describe history)
- [ ] `git mv advent-of-code-2026 examples/advent-of-code-2026`; fix
      `PROVABLE_LISP_CLI` in its `build.sh` files
- [ ] Decide whether `provable-lisp/` becomes the repo root (recommended: yes,
      done by filter-repo's `--path-rename provable-lisp/:` in step 4, which
      also rewrites the old commits) — if so, paths fixed above must be
      relative to the new root (`$ZED_WORKTREE_ROOT/rust/…`,
      `../../rust/target/…` from the examples)
- [ ] Build and tests pass; commit; push `waterfall`

## 4. Filter the history (in a scratch clone)

- [ ] `git clone --no-local` this repo to a scratch directory; check out
      `waterfall`
- [ ] `git filter-repo` keeping only:
      `cannon-lisp/`, `provable-lisp/`, `advent-of-code-2026/`,
      `examples/advent-of-code-2026/`, `.github/workflows/provable-lisp-pages.yml`,
      `.zed/`, `plans/` — not `flake.nix`, `flake.lock` or `LICENSE.txt`,
      whose upstream history would bring mm0 commits along; add those three
      in a fresh commit after the filter — with `--path-rename cannon-lisp/:` and `--path-rename provable-lisp/:`
      if the root is promoted (check for clashes with root files first)
- [ ] Drop the other branches and the `upstream` remote; keep `waterfall` as
      `main`
- [ ] Check: `git log` starts at the rewrite of 39bd5fb2 ("start from a copy
      of nqthm-repl") or the first advent commit, whichever is older; every
      cannon-lisp commit is there and no mm0 commit is; the tree
      at HEAD matches step 3's tree (less the removed directories)
- [ ] Fresh-checkout build: `nix develop`, `build.sh`, `web/build.sh`, spec
      tests, `cargo test`
- [ ] New top-level `README.md` (from `provable-lisp/README.md`) and a line
      crediting mm0 and its license; check `LICENSE.txt` applies (mm0 is CC0)

## 5. Publish

- [ ] Rename the current GitHub repo `raymyers/provable-lisp` →
      `raymyers/mm0-provable-lisp-fork` (frees the name; old links redirect
      until the name is reused — note that a new repo of the same name ends
      the redirect)
- [ ] Create a new, non-fork `raymyers/provable-lisp`; push the filtered
      `main`
- [ ] Enable GitHub Pages (Actions source); trigger the Pages workflow on
      `main` (its `branches: [waterfall]` becomes `[main]`); check the site
- [ ] Archive the old fork (or delete it once nothing points at it)

## 6. Afterwards

- [ ] Local: re-clone to `~/dev/provable-lisp` (or repoint this checkout's
      `origin` and reset), move any stashes/worktrees over
- [ ] Claude memory: update the project path and the notes that name
      `cannon-lisp/` and the Nix paths
- [ ] Zed extension / `canon lsp` settings: point at the new paths
- [ ] Bumping mm0 later: change the rev in `Cargo.toml`, `flake.nix` (`nix flake
      update mm0`) and the Pages workflow together
