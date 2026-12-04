#lang provable-lisp :syntax pythonic
# Every form of the language, once. all.sexpr.lisp and all.pythonic.lisp are
# this one file in the two syntaxes: test/syntax.test.mjs converts each to
# the other, and both must come out as written (docs/adr/0010-syntaxes.md).
## A comment keeps its leader: two characters here.

import("lib.lisp")

# ---- types: a record, a union with type parameters, an alias, constants
type Point | point(x: Nat, y: Nat)
type Tree(A)
| leaf  # a constructor without fields
| node(left: Tree(A), val: A, right: Tree(A))
type Shape
| circle(r: Nat)
| rect(w: Nat, h: Nat)
| empty
type Entry(K, V) | entry(key: K, val: V)
alias Pairs(K, V): List(Entry(K, V))
const limit := 100
const primes: List(Nat) := list(2, 3, 5)
const greeting := "say \"hi\"\n"
const below: Int := -12

# ---- defs: match, if, let, fn, operators
fun nodes(t: Tree(A)) -> Nat:
  match t
  | leaf: 0
  # a comment before a case
  | node(l, _, r): 1 + nodes(l) + nodes(r)

fun range(lo: Nat, hi: Nat) -> List(Nat):
  :measure hi - lo
  if lo >= hi:
    nil
  else:
    cons(lo, range(lo + 1, hi))

fun map(f: A -> B, xs: List(A)) -> List(B):
  match xs
  | nil: nil
  | cons(h, t): cons(f(h), map(f, t))

fun shift(k: Nat, xs: List(Nat)) -> List(Nat):
  map(fn(x): x + k, xs)

fun apply_op(op: Nat -> Nat -> Nat, a: Nat, b: Nat) -> Nat:
  op(a, b)

fun area(s: Shape) -> Nat:
  match s
  | circle(:r r): 3 * r * r
  | rect(:w w, :h h): w * h
  | empty: 0

fun lookup(k: Nat, m: Pairs(Nat, Nat)) -> Maybe(Nat):
  match m
  | nil: none
  | cons(entry(k2, v), rest):
    if k = k2:
      some(v)
    else:
      lookup(k, rest)

fun score(p: Point, m: Pairs(Nat, Nat)) -> Nat:
  let moved := change(p, :x get(p, :x) + 1, :y 0),
      bonus := lookup(get(p, :y), m) ?? 0:
    if get(moved, :x) < limit and (bonus = 0 or not(bonus = 1)):
      2 * get(moved, :x) + apply_op(+, bonus, 1) + (limit - bonus % 7)
    else:
      (bonus + 1) - (5 - 2)

fun classify(n: Nat) -> Nat:
  if n = 0:
    0
  elif n < 10:
    1
  elif n < limit:
    let m := n / 10: m + 2
  else:
    3

# ---- mutual recursion
type Rose | rose(val: Nat, kids: List(Rose))
mutual:
  fun rsum(t: Rose) -> Nat:
    match t
    | rose(v, ks): v + rsums(ks)
  fun rsums(ts: List(Rose)) -> Nat:
    match ts
    | nil: 0
    | cons(h, r): rsum(h) + rsums(r)

# ---- interfaces
interface Sized(T):
  size_of(x: T) -> Nat
  prop bounded(x: T): size_of(x) <= size_of(x) + 1
impl PointSized Sized(Point):
  size_of(p: Point) -> Nat: get(p, :x) + get(p, :y)
fun total(S: Sized(T), xs: List(T)) -> Nat:
  match xs
  | nil: 0
  | cons(h, t): S.size_of(h) + total(S, t)

# ---- theorems, options and hints
thm app_nil(xs: List(A)): app(xs, nil) = xs
thm app_assoc(xs: List(A), ys: List(A), zs: List(A)):
  app(app(xs, ys), zs) = app(xs, app(ys, zs))
thm len_app(xs: List(A), ys: List(A)):
  len(app(xs, ys)) = len(xs) + len(ys)
  :rule_classes nil
thm len_app_twice(xs: List(A)):
  len(app(xs, xs)) = 2 * len(xs)
  :hints [
    ["Goal", :use [:instance(len_app, xs: xs, ys: xs)], :do_not [generalize]]
  ]  # a comment after a form
thm len_map(f: A -> B, xs: List(A)):
  len(map(f, xs)) = len(xs)
  :hints [["Goal", :induct map(f, xs), :in_theory disable(app_nil)]]
  :rule_classes [:rewrite]
thm classify_small(n: Nat): implies(0 < n and n < 10, classify(n) = 1)
in_theory(disable(app_assoc))

# ---- tests, and the one action
test area_example(): area(rect(2, 3)) = 6
test shift_keeps_len(k: Nat, xs: List(Nat)): len(shift(k, xs)) = len(xs)

fun main() -> IO(Unit):
  print("Hello, world!")
# the end
