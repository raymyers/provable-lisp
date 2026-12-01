# Provable Lisp for Zed

Syntax highlighting, an outline (each `defun`, `defthm`, `deftype`, ..., and
the members of a `mutual` group), bracket matching, indentation, comment
toggling and a run button on every `defthm`.

The tree-sitter grammar is `../tree-sitter-provable-lisp`; it follows canon's
reader (`rust/src/syntax.rs`).

Files are recognised by a `#lang provable-lisp` first line, and `.lisp` files
are claimed too (Zed has no Common Lisp language built in; if another
extension provides one, `file_types` in your settings decides).

## Development

`./dev.sh` regenerates and tests the parser, snapshots the working-tree
grammar into a private git repo, and writes a copy of the extension pointed
at it to `dev/extension` (gitignored), so nothing has to be committed to try
a change. The first time, in Zed run `zed: install dev extension` and pick
`dev/extension`. After each later `./dev.sh`, run
`zed: rebuild dev extension`. Zed builds the grammar itself (it fetches
wasi-sdk), and `zed: open log` shows build errors. `dev.sh` uses `tree-sitter`
from the PATH, or from Nix.

The checked-in `extension.toml` points at GitHub, with `rev` a commit that
contains the grammar. After changing `grammar.js`, commit the regenerated
parser and update `rev`. A pushed `rev` is needed for anyone installing from
GitHub.

## Tasks

Zed extensions cannot ship tasks. This repository's `.zed/tasks.json` (at the
repository root) has them, calling `cannon-lisp/rust/target/release/canon`;
build it first. Elsewhere, copy `tasks.json` from here into the project's
`.zed/tasks.json` (or `~/.config/zed/tasks.json`); it expects `canon` on the
PATH. Two tasks check the current
file (with and without `--verdict`); the other two are tagged
`provable-lisp-defthm`, so they run from the button beside a theorem:
`canon check FILE --only NAME --steps` and `canon advise FILE NAME`.

## Not yet

No diagnostics or hover: those need a language server, and canon has none
yet.
