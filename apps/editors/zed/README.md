# Provable Lisp for Zed

Checking as you type, from provable's language server (`provable lsp`):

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

Both syntaxes are covered (`docs/adr/0010-syntaxes.md`): a file whose first
line is `#lang provable-lisp :syntax pythonic` gets all of the above for
pythonic (`fun`, `thm`, `type`, ..; `#` comments; a new line after a `:` is
indented). The two are one Zed language, "Provable Lisp", because Zed picks
a language by the file's suffix before it looks at the first line: the
grammar reads the `#lang` line and parses the rest accordingly, and
`overrides.scm` gives a pythonic file its comment character. A theorem's
run button passes its name as the file writes it (`app_nil`), which
`provable check --only` and `provable advise` take for a pythonic file.

The tree-sitter grammar is `../tree-sitter-provable-lisp`. For sexpr it
follows provable's reader (`src/provable/src/syntax.rs`). For pythonic it reads
less than provable does (`src/provable/src/doc.rs`): the top-level forms (a form
starts in the first column; `src/scanner.c` finds its end, by the rule of
`apps/web/forms.js`), the groups in parentheses and brackets, a defining
keyword with its name, and calls. Blocks are not nodes, so the outline has
the top-level definitions and a `mutual` group's members, and no members of
an `interface`.

Files are recognised by the `.provable` suffix or a `#lang provable-lisp`
first line. `.lisp` files are left to Common Lisp.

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
contains the grammar. After changing `grammar.js` or `src/scanner.c`, commit
the regenerated parser and update `rev`. A pushed `rev` is needed for anyone installing from
GitHub.

## Tasks

Zed extensions cannot ship tasks. This repository's `.zed/tasks.json` (at the
repository root) has them, calling `src/provable/target/release/provable`;
build it first. Elsewhere, copy `tasks.json` from here into the project's
`.zed/tasks.json` (or `~/.config/zed/tasks.json`); it expects `provable` on the
PATH. Two tasks check the current
file (with and without `--verdict`); the other two are tagged
`provable-lisp-defthm`, so they run from the button beside a theorem:
`provable check FILE --only NAME --steps` and `provable advise FILE NAME`.

## The language server

The extension's Rust code (`src/lib.rs`) starts `provable lsp`. It finds
`provable` at `lsp.provable.binary.path` in Zed's settings, then on the PATH, then
built in the worktree (`src/provable/target/release/provable`). Build it
with `cd src/provable && cargo build --release`, and run
`editor: restart language server` after rebuilding. Building the extension
needs rustup on the PATH, for the `wasm32-wasip2` target.

```json
{ "lsp": { "provable": { "binary": { "path": "/path/to/provable" } } } }
```

The server was called `provable` until plan 0006: a setting `lsp.provable.binary.path`
in Zed's settings is now `lsp.provable.binary.path`.

`test/lsp.test.mjs` tests the server as an editor drives it.
