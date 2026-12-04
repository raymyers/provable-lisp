#lang provable-lisp :syntax pythonic
# Forms outside the sugar. This file does not check: it holds shapes no
# program has, which convert all the same, since every list has a plain
# spelling (docs/adr/0010-syntaxes.md). shapes.sexpr.lisp and
# shapes.pythonic.lisp are this one file in the two syntaxes.

# ---- atoms, and lists that are no call
a-symbol
12
-3
"a \"string\"\twith a \\"
[]
[[]]
[1, 2, 3]
[f(x), y]
["Goal", :use [a, b], :expand [f(x)]]

# ---- a form's keyword where it is no form: in brackets, or an atom
[defun, f]
[if, a, b]
[match, x, leaf, a()]
[let, x(), y]
[fn, x, y]
[fn, x(), a, b]
f(if, match, fn, mutual)
(if) + 1
match (mutual)
| (mutual): 0
[defconstant]
[mutual]

# ---- operators: as calls, as arguments, nested
+()
+(1)
-(x)
f(+, -, 1)
(:k) + 1
a + b = c * (d + e) = (a - b) - c = a - (b - c)
(a or b) and (c and d) and a = b = c and not(e)
(A -> B) -> C -> m ?? d
<(
  a-long-name-for-a-term + another-long-name,
  the-third-long-name(x, y) * and-a-fourth(z)
)

# ---- keywords with and without values
f(:a :b, :c d, :e)
:instance(thm, x: g(y), z: 1, w)
g(:use thm, :do-not [], :rule-classes :linear)

# ---- binders, constructors and members where they do not fit
x(y(T))
deftype T:
  c(x())
  d(y: T, z)
  e(:k y(T))
definterface I:
  (f(x) -> B)
  g(a) -> B: c
  5
  h(x)
  [defun, a(), b]
defun g(x, y: Nat, [z(), Nat]) -> Nat:
  1
defconstant c -> T:
  v
  w

# ---- comments: where the sugar has a place for them, and where it has none
defun h(
  x: Nat,  # after a parameter
  # before a parameter
  y: Nat
) -> Nat:
  # before the body
  +(
    x,  # after an operand
    y
  )
[
  defun,  # after the keyword
  k,
  [],
  Nat,
  1
]
list(
  1,
  2
  # after the last element
)
match x
| a: 1  # after a case
# before a case
| b: 2
