# Repo migration: provable-lisp as its own repository

Goal: a fresh, non-fork GitHub repository for Provable Lisp. Its history is
the cannon-lisp history, filtered out of the mm0 fork (`raymyers/provable-lisp`,
a GitHub fork of `digama0/mm0`), and mm0 comes from upstream through Cargo
and the Nix flake instead of being carried in the tree.

Decisions (2026-12-03):

- New repo with filtered history (`git filter-repo`), not a rearrangement of
  the fork. 1400 of the fork's 1600 commits were mm0's, and only GitHub
  Support can detach a fork.
- Clean break: nothing more is pushed to the old fork. It's archived once the
  new repo is ready.
- `cannon-lisp/` becomes the repo root, regrouped into five folders:
  `src/` (canon, theories, base library), `apps/` (web, editors), `docs/`,
  `test/` (with `bench/`), `examples/`.
- `nqthm-repl/` is dropped. Its CodeMirror build moves to `apps/web/vendor-src`.
- `advent-of-code-2026/` is kept, as `examples/advent-of-code-2026/`.
- mm0 is pinned to the fork point `0d414c0bfdaaeb7fea571895127abc1fa5a3d956`.
  The fork had no changes to any mm0 directory.
- Agent context lives in the repo, in `AGENTS.md` (`CLAUDE.md` imports it).

## 1. Filter (done)

- [x] Commit pending work in the fork (`57e39ca7`, then this plan `061b9817`)
- [x] `git filter-repo` on a clone of `waterfall`, keeping `cannon-lisp/`
      (renamed to the root), `advent-of-code-2026/` (renamed to
      `examples/advent-of-code-2026/`), `.zed/`, the Pages workflow and
      `plans/`. That leaves 213 commits, from "start from a copy of
      nqthm-repl" on, with no mm0 commits. `flake.nix`, `flake.lock` and
      `LICENSE.txt` were left out because their upstream history would bring
      mm0 commits along, and were added fresh.
- [x] Placed at `~/dev/provable-lisp`, branch `main`, no remotes

## 2. Layout (done)

- [x] `rust/` → `src/canon/`; `src/canon/base.lisp` → `src/lib/base.lisp`;
      `theories/` → `src/theories/`
- [x] `web/` → `apps/web/`; `editors/` → `apps/editors/`
- [x] `cannon-lisp-core.md` → `docs/language.md`; `guides/`, `lessons/`,
      `notes/` → under `docs/`
- [x] `bench/` → `test/bench/`
- [x] The root `acl2.mm0` copy removed: canon embeds `src/theories/acl2.mm0`
      and the generated `src/theories/acl2.mmb`. mm0-c's wasm build goes
      straight to `apps/web/wasm/`.
- [x] Paths rewritten in code, scripts, tests, `.zed/tasks.json`, the Zed
      extension, README, the guide and the spec comments. ADRs, trials, plans
      and notes keep the old paths, because they describe history.

## 3. mm0 as a dependency (done)

- [x] `src/canon/Cargo.toml`: `mm0b_parser`, `mm0_util` as git deps at the rev
- [x] `src/canon/build.rs`: mm0-c from `MM0_SRC`, else `.deps/mm0`
- [x] `build.sh`: fetches mm0 at `MM0_REV` into `.deps/mm0` unless `MM0_SRC`
      is set; uses `MM0RS`, then mm0-rs on PATH, then builds it into
      `.deps/target`. The `acl2.mmb` it builds is byte-identical to the
      fork's.
- [x] `flake.nix`: `mm0` input (flake = false) at the rev; `packages.mm0-rs`
      from it; `devShells.default` with rust (+ wasm32), node, emscripten,
      mm0-rs and `MM0_SRC`. `nix build .#mm0-rs` works.
- [x] The CodeMirror bundle is built from `apps/web/vendor-src` by
      `apps/web/build.sh`
- [x] Pages workflow: triggers on `main`, checks out mm0 at `MM0_REV` into
      `.deps/mm0`, and runs `build.sh` and `apps/web/build.sh`

## 4. Agent context (done)

- [x] `AGENTS.md`: layout, the Nix environment (node, emcc, ACL2, SBCL),
      build and gate, direction (ADR 0003), the trusted-base rule, conventions
- [x] `CLAUDE.md` imports `AGENTS.md`

## 5. Verify

- [x] `./build.sh`, `cargo build --release`, `apps/web/build.sh` from a
      fresh tree
- [x] Gate (2026-12-03): cargo test, lessons, all benchmarks at baseline,
      lsp, extract, require-store, incremental and 8 browser tests pass. 4
      spec cases failed while a `nix build` ran alongside, and all 505 pass
      when run alone.
- [x] A fresh clone, inside `nix develop` (MM0_SRC, mm0-rs and emcc from the
      flake): `./build.sh`, `apps/web/build.sh`, then the full gate, which
      passed (GATE OK, spec 505 of 505, all benchmarks at baseline, 8 browser
      tests). `python3` was added to the dev shell for `test/extract/run.sh`.

## 6. Publish (done, 2026-12-03)

- [x] The old repo's Pages site was turned off; the fork was renamed
      `raymyers/mm0-provable-lisp-fork` and archived. `~/dev/mm0`'s `origin`
      points at the new name.
- [x] A non-fork `raymyers/provable-lisp` was created and `main` pushed
- [x] GitHub Pages deploys by Actions at the same URL,
      https://raymyers.github.io/provable-lisp/. The first push started no
      run (the path filter had no earlier commit to compare with), so the
      workflow was started by hand. Build and deploy passed, and the editor,
      lessons, wasm and CodeMirror bundle all load.
- [x] Zed extension: the grammar `rev` in `apps/editors/zed/extension.toml`
      is `d26d900`, a pushed commit of the new repo (the old rev's hash was
      rewritten by the filter)
- [x] Pages workflow actions bumped to their Node 24 releases (checkout v7,
      cache v6, setup-node v7 with Node 24, setup-emsdk v16,
      upload-pages-artifact v5, deploy-pages v5). The `.nojekyll` step was
      dropped, since Actions deployments don't run Jekyll and the artifact
      now leaves out hidden files.
- [ ] Optional: a CI workflow that runs `test/waterfall-gate.sh --quick`

## 7. Afterwards

- [x] Work from `~/dev/provable-lisp`. `~/dev/mm0` stays as the archive.
- [x] Claude memory for `~/dev/mm0` points here. Durable context goes in
      `AGENTS.md`, not memory.
- [ ] Bumping mm0 later: change the rev in `src/canon/Cargo.toml`,
      `flake.nix` (then `nix flake lock`), `build.sh` and the Pages workflow
      together, then run the gate
