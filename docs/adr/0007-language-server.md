# ADR 0007: A language server, `canon lsp`, on the editor's incremental checker

- Status: accepted (2026-12-01)
- Date: 2026-12-01

## Context

Provable Lisp has a Zed extension (`editors/zed`) with a tree-sitter grammar
for highlighting and the outline. Its tasks ran `canon check` in a terminal,
which gives no feedback in the code. The web editor (`web/`) does give that
feedback, by running the incremental checker of ADR 0005 in a worker and
marking each item. A desktop editor needs the same thing through the
Language Server Protocol.

## Decision

1. **`canon lsp`, in the canon crate** (`rust/src/lsp.rs`), over stdio. It is
   native only: `serde_json` is a dependency for non-wasm targets, so the
   browser build is unchanged.

2. **One `Checker` per open file, as the web editor's worker uses it.** An
   edit calls `Checker::update` with the open files' texts over the disk,
   then `step` form by form. Diagnostics are published after every form, so
   results arrive in order. A newer version of the file stops the check after
   the current form. Edits are debounced by 200 ms, and a save checks every
   open file again, since one may import another.

3. **Checking runs on one worker thread.** A `Checker` holds `Rc`s, so it
   stays there. The main thread reads messages, and answers hovers and code
   actions from what the worker last published, kept as plain data (byte
   ranges and strings).

4. **What a diagnostic says comes from what `canon check` prints:**
   - an `error` or `warning` goes at its `:at`, over the token or form
     there; without one, or for a place in another file, on the item's name;
   - a `false` gate line becomes "NAME is false, for xs = .., ys = ..";
   - an `open` gate line becomes the key checkpoint: the goal it is stuck
     at, its hypotheses and its goal;
   - a load error goes at its `:at`.

   The checker's units start with the forms of the files a file imports
   (`units_of`), so the file's form `k` is unit `Checker::main_start() + k`.
   What the imported units find belongs to those files.

5. **Suggestions are tried before they are recommended.** A checkpoint's
   `:suggest` lemmas are only tested on examples; some do not help, and some
   cannot be proved. They are offered as quick fixes at once, marked "not
   tried yet". When nothing is left to check, the worker tries each failed
   theorem's suggestions on a second checker in the full suggestion mode
   (`Checker::verify_begin`, as the web editor's second worker does). An edit
   stops the trials. The quick fixes then become the lemmas that make the
   theorem prove, the ones that prove themselves first, then those that clear
   the checkpoint. Suggestions that do not help are dropped. A hint
   suggestion is not offered yet: it edits the theorem's `:hints`.

6. **Hovers** on a theorem's name show its recorded proof steps (clipped at
   80 lines), or its checkpoints.

7. **Names: hovers, completion, go-to-definition** (added the same day).
   `library.rs` reads the names a file sees from the text, as the web
   editor's `web/library.js` does: the file's declarations, those of the
   files it imports (by `(import "..")`, transitively, the open files' texts
   over the disk), Base's, and the built-ins. The built-ins are not copied:
   `library.rs` reads the `B('kind', 'name', 'sig', 'doc')` lines of
   `web/library.js` at compile time, so both editors describe them alike.
   Reading the text, not the checked program, means the names are there
   while the file does not check. A hover on a theorem's name keeps
   precedence (point 6) while the text is the one the worker checked.

8. **The Zed extension starts the server** (`editors/zed/src/lib.rs`). It
   looks for `canon` at `lsp.canon.binary.path` in the settings, then on
   the PATH, then built in the worktree.

9. **A mark on every form** (added 2026-12-02), as the web editor's gutter
   has: accepted, false, not proved, an error, waiting on an item before it,
   being checked, not reached yet. The protocol has no gutter, and a
   diagnostic on each accepted form would fill the editor's list of
   problems, so the marks are inlay hints (`textDocument/inlayHint`) at the
   end of each form's first line. The server publishes once before the first
   form is checked (what an edit kept is marked at once), and asks the
   editor to fetch the hints again (`workspace/inlayHint/refresh`) whenever
   a mark changes. Zed shows inlay hints only where the settings turn them
   on; the repository's `.zed/settings.json` does.

## Alternatives

- **Run `canon check` as a process on save, and parse its output.** That
  needs no new code in canon, but it checks the whole file every time (ADR
  0005: seconds where the incremental checker takes a tenth), and gives
  nothing while typing.
- **A separate crate for the server.** It would keep `serde_json` out of
  canon, but it would need the checker's internals (`Checker`,
  `StepOutput`) as a public API across crates. The module is small and
  native only.
- **Use `lsp-server` or `tower-lsp`.** These are more dependencies, and an
  async runtime, for four requests and five notifications.

## Consequences

- Any LSP client can use it (Neovim, Helix, VS Code with a small wrapper),
  not only Zed.
- `test/lsp.test.mjs` drives the server as an editor does, and it is in the
  gate (step 5).
- The web editor assumes that unit `k` is form `k`. A file with imports in
  the web editor would mark the wrong forms; that is not fixed here.
- Not done yet: hint suggestions as quick fixes, the outline from the
  server (the extension takes it from tree-sitter), and
  `--verdict`'s mm0-c check, which stays a task.
