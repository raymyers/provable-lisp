# IO

`provable guide io` prints this page.

**Status: planned, not implemented.** This page is a design for future work; don't write code that depends on it yet. Today only `(print x)` in an `IO` def works. `do` blocks report E016, `extern` reports E001, and the other actions on this page are unknown names (E002). This page is the contract for implementing them, and it changes nothing in the logic: `IO` stays outside it.

## The rule

A def returning `(IO A)` is an action. Actions are outside the logic:

- They may loop forever, and need no termination argument.
- No property and no pure def may call them (E012).
- `provable audit` lists every one of them as unverified.

So keep `IO` thin. Put the logic in a pure function the spec covers, and leave the action only the reading and writing:

```lisp
(deftype State (state (total Nat) (count Nat)))

(defun step ((s State) (line String)) State ...)   ; pure: the spec is about this
(defun report ((s State)) String ...)              ; pure

(defun loop ((s State)) (IO Unit)
  (do (<- line (read-line))
      (match line
        (none (print (report s)))
        ((some l) (loop (step s l))))))

(defun main () (IO Unit) (loop (state 0 0)))
```

## `do` blocks

`(do step ... last)` runs its steps in order, and its value is `last`'s.

| Step | Meaning |
| --- | --- |
| `(<- x action)` | Runs `action`, and binds its result to `x` for the steps after it. |
| `action` | Runs an `(IO Unit)` action. |
| `(let ((x e) ...))` | Binds pure values for the steps after it. |

The last step is an action, so `(pure v)` ends a block whose value is the pure value `v`. `if`, `match` and `let` work in `IO` defs as anywhere else, with an action in each branch.

A step whose result is not `Unit` and is never used is an error: `(do (read-file p) (print "done"))` reads the file and drops it. Bind it with `(<- _ ...)` to drop it on purpose. The audit also flags each place where a `do` block computes a pure value and never uses it.

## Actions

| Action | Type |
| --- | --- |
| `(print x)` | `(IO Unit)`. Prints a value, or a string without quotes, and a newline. |
| `(read-line)` | `(IO (Maybe String))`. `none` at end of input. |
| `(args)` | `(IO (List String))`. The command-line arguments after the file. |
| `(exit code)` | `(IO Unit)`, with `code` a `Nat`. Ends the program. |
| `(read-file path)` | `(IO (Maybe String))`. `none` when the file can't be read. |
| `(write-file path text)` | `(IO Bool)`. `false` when the file can't be written. |
| `(run-process cmd args)` | `(IO (Maybe Exit))`, with `(deftype Exit (exit-status (code Nat) (out String) (err String)))`. |
| `(connect host port)` | `(IO (Maybe Socket))`. |
| `(listen port)` | `(IO (Maybe Listener))`. |
| `(accept l)` | `(IO (Maybe Socket))`. |
| `(send sock text)` | `(IO Bool)`. |
| `(recv sock)` | `(IO (Maybe String))`. `none` when the peer has closed. |
| `(close sock)` | `(IO Unit)`. |

Every action that can fail returns `Maybe` or `Bool`, so the code that handles a failure is ordinary code. Nothing throws.

`Socket` and `Listener` are opaque handles. They can't be compared, printed or stored in data the logic sees.

## Concurrency

| Action | Type |
| --- | --- |
| `(spawn action)` | `(IO (Task A))` for an `(IO A)` action. Starts it. |
| `(await task)` | `(IO A)`. Waits for it to finish. |
| `(chan)` | `(IO (Chan A))`. A channel between tasks. |
| `(chan-send c v)` | `(IO Unit)`. |
| `(chan-recv c)` | `(IO A)`. Waits for a value. |

Tasks share nothing but channels. Values sent over a channel are first-order data, copied. For parallel speed-up of pure work, use `par` instead (`provable guide par`), which is deterministic and stays inside the logic.

## Foreign code: `extern`

`extern` declares a function implemented outside Provable Lisp, in JavaScript for the CLI:

```lisp
(extern read-config ((path String)) (IO (Maybe Config)) :js "./config.mjs#readConfig")
```

- **An extern must return `IO`.** Provable Lisp can't check foreign code, so it stays outside the logic with the other actions.
- Arguments and results are first-order data. The runtime converts them: numbers to `BigInt`, strings to strings, Bools to booleans, lists to arrays, a constructor to `{c: name, args: [...]}`. A result of the wrong shape stops the program with an error naming the extern.
- The audit lists every extern with the other unverified `IO`.

## In the logic and the kernel

None of this reaches the logic. The elaborator rejects any property or pure def that calls an action or an extern, so the kernel never sees one. `provable check` treats `IO` defs only as code to type-check, and `provable run` is the only command that runs them.
