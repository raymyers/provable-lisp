# Provable Lisp for Zed

Checking as you type, from canon's language server (`canon lsp`):

- errors and warnings where they are;
- a false theorem with its counterexample, and a stuck theorem with its key
  checkpoint, on the theorem's name.

Every form has a mark at the end of its first line, as the web editor has
in its gutter: `✓` accepted (`✓ proved` for a theorem), `✗ false`,
`✗ not proved`, `✗ error`, `– waits` (on an item before it that is not
proved), `… checking`, and `·` for a form not reached yet. The marks are
inlay hints (Zed has no way for a server to draw in the gutter), and Zed
shows inlay hints only where they are on. This repository's
`.zed/settings.json` turns them on; elsewhere add this to your settings:

```json
{ "languages": { "Provable Lisp": { "inlay_hints": { "enabled": true, "show_background": true, "edit_debounce_ms": 0 } } } }
```

Hovering a theorem's name shows its proof steps, or its checkpoints; any
other name, its signature, where it is defined, its doc and, for a def, the
theorems about it. Completion and go-to-definition (F12) cover the file, the
files it imports, Base and the built-ins. The
quick fixes (`cmd-.`) add a suggested lemma. Once the file is checked, the
server tries each suggestion and lists first the lemmas that make the theorem
prove.

Also: syntax highlighting, an outline (each `defun`, `defthm`, `deftype`, ..., and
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

## The language server

The extension's Rust code (`src/lib.rs`) starts `canon lsp`. It finds
`canon` at `lsp.canon.binary.path` in Zed's settings, then on the PATH, then
built in the worktree (`cannon-lisp/rust/target/release/canon`). Build it
with `cd cannon-lisp/rust && cargo build --release`, and run
`editor: restart language server` after rebuilding. Building the extension
needs rustup on the PATH, for the `wasm32-wasip2` target.

```json
{ "lsp": { "canon": { "binary": { "path": "/path/to/canon" } } } }
```

`test/lsp.test.mjs` tests the server as an editor drives it.
