#lang provable-lisp :syntax pythonic
# Forms outside the sugar. This file does not check: it holds shapes no
# program has, which convert all the same, since every list has a plain
# spelling (docs/adr/0010-syntaxes.md). shapes.sexpr.lisp and
# shapes.pythonic.lisp are this one file in the two syntaxes.

# ---- atoms, and lists that are no call
a_symbol
12
-3
"a \"string\"\twith a \\"
[]
[[]]
[1, 2, 3]
[f(x), y]
["Goal", :use [a, b], :expand [f(x)]]

# ---- a form's keyword where it is no form: in brackets, or an atom
defun(f)
[if, a, b]
[match, x, leaf, a()]
[let, x(), y]
[fn, x, y]
[fn, x(), a, b]
f(if, match, fn, mutual)
if + 1
match (mutual)
| (mutual): 0
defconstant()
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
a_long_name_for_a_term + another_long_name <
    the_third_long_name(x, y) * and_a_fourth(z)

# ---- keywords with and without values
f(:a :b, :c d, :e)
:instance(thm, x: g(y), z: 1, w)
g(:use thm, :do_not [], :rule_classes :linear)

# ---- binders, constructors and members where they do not fit
x(y(T))
type T
| c(x())
| d(y: T, z)
| e(:k y(T))
interface I:
  (f(x) -> B)
  g(a) -> B: c
  5
  h(x)
  defun(a(), b)
fun g(x, y: Nat, [z(), Nat]) -> Nat:
  1
const c: T :=
  v
  w

# ---- if: else and elif as symbols, an elif with a comment, an if as a value
f(else, elif)
if else:
  else
else:
  elif
if a:
  1
# before an elif
elif b:
  2
elif c:
  3
else:
  4
g(if a: 1 else: 2, 1 + (if b: (if c: 3 else: 4) else: 5))

# ---- pythonic's keywords as sexpr names; sexpr's, where pythonic has others
[fun, f, [x(T)], R, x]
g(fun, thm, type, const, [type, T])
fun f(type: Nat, if: Bool) -> Nat:
  type + 1
g(if c: (type) else: test, 1 + (mutual))
impl (type) (impl):
  m() -> Nat: 1
if a = (mutual):
  1
else:
  2
deftype()
deftype(T)

# ---- comments: where the sugar has a place for them, and where it has none
fun h(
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

# ---- names that pythonic writes between backticks: an operator's character
# ends a name there, and its _ is sexpr's -
odd_names(
  `a_b`,
  `string->list`,
  `1+`,
  `*global*`,
  `nat<`,
  <=>,
  _,
  -5,
  x_1 - 1
)
