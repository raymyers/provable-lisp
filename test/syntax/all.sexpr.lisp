#lang provable-lisp
; Every form of the language, once. all.sexpr.lisp and all.pythonic.lisp are
; this one file in the two syntaxes: test/syntax.test.mjs converts each to
; the other, and both must come out as written (docs/adr/0010-syntaxes.md).
;; A comment keeps its leader: two characters here.

(import "lib.lisp")

; ---- types: a record, a union with type parameters, an alias, constants
(deftype Point (point (x Nat) (y Nat)))
(deftype (Tree A)
  leaf ; a constructor without fields
  (node (left (Tree A)) (val A) (right (Tree A))))
(deftype Shape (circle (r Nat)) (rect (w Nat) (h Nat)) empty)
(deftype (Entry K V) (entry (key K) (val V)))
(defalias (Pairs K V) (List (Entry K V)))
(defconstant limit 100)
(defconstant primes (List Nat) (list 2 3 5))
(defconstant greeting "say \"hi\"\n")
(defconstant below Int -12)

; ---- defs: match, if, let, fn, operators
(defun nodes ((t (Tree A))) Nat
  (match t
    (leaf 0)
    ; a comment before a case
    ((node l _ r) (+ 1 (nodes l) (nodes r)))))

(defun range ((lo Nat) (hi Nat)) (List Nat)
  :measure (- hi lo)
  (if (>= lo hi) nil (cons lo (range (+ lo 1) hi))))

(defun map ((f (-> A B)) (xs (List A))) (List B)
  (match xs (nil nil) ((cons h t) (cons (f h) (map f t)))))

(defun shift ((k Nat) (xs (List Nat))) (List Nat)
  (map (fn (x) (+ x k)) xs))

(defun apply-op ((op (-> Nat Nat Nat)) (a Nat) (b Nat)) Nat
  (op a b))

(defun area ((s Shape)) Nat
  (match s ((circle :r r) (* 3 r r)) ((rect :w w :h h) (* w h)) (empty 0)))

(defun lookup ((k Nat) (m (Pairs Nat Nat))) (Maybe Nat)
  (match m
    (nil none)
    ((cons (entry k2 v) rest) (if (= k k2) (some v) (lookup k rest)))))

(defun score ((p Point) (m (Pairs Nat Nat))) Nat
  (let ((moved (change p :x (+ (get p :x) 1) :y 0))
        (bonus (?? (lookup (get p :y) m) 0)))
    (if (and (< (get moved :x) limit) (or (= bonus 0) (not (= bonus 1))))
      (+ (* 2 (get moved :x)) (apply-op + bonus 1) (- limit (% bonus 7)))
      (- (+ bonus 1) (- 5 2)))))

(defun classify ((n Nat)) Nat
  (if (= n 0)
    0
    (if (< n 10) 1 (if (< n limit) (let ((m (/ n 10))) (+ m 2)) 3))))

; ---- mutual recursion
(deftype Rose (rose (val Nat) (kids (List Rose))))
(mutual
  (defun rsum ((t Rose)) Nat
    (match t ((rose v ks) (+ v (rsums ks)))))
  (defun rsums ((ts (List Rose))) Nat
    (match ts (nil 0) ((cons h r) (+ (rsum h) (rsums r))))))

; ---- interfaces
(definterface (Sized T)
  (size-of ((x T)) Nat)
  (defprop bounded ((x T)) (<= (size-of x) (+ (size-of x) 1))))
(defimpl PointSized (Sized Point)
  (size-of ((p Point)) Nat (+ (get p :x) (get p :y))))
(defun total ((S (Sized T)) (xs (List T))) Nat
  (match xs (nil 0) ((cons h t) (+ (S.size-of h) (total S t)))))

; ---- theorems, options and hints
(defthm app-nil ((xs (List A))) (= (app xs nil) xs))
(defthm app-assoc ((xs (List A)) (ys (List A)) (zs (List A)))
  (= (app (app xs ys) zs) (app xs (app ys zs))))
(defthm len-app ((xs (List A)) (ys (List A)))
  (= (len (app xs ys)) (+ (len xs) (len ys)))
  :rule-classes nil)
(defthm len-app-twice ((xs (List A)))
  (= (len (app xs xs)) (* 2 (len xs)))
  :hints (("Goal"
           :use ((:instance len-app (xs xs) (ys xs)))
           :do-not (generalize)))) ; a comment after a form
(defthm len-map ((f (-> A B)) (xs (List A)))
  (= (len (map f xs)) (len xs))
  :hints (("Goal" :induct (map f xs) :in-theory (disable app-nil)))
  :rule-classes (:rewrite))
(defthm classify-small ((n Nat))
  (implies (and (< 0 n) (< n 10)) (= (classify n) 1)))
(in-theory (disable app-assoc))

; ---- tests, and the one action
(deftest area-example () (= (area (rect 2 3)) 6))
(deftest shift-keeps-len ((k Nat) (xs (List Nat)))
  (= (len (shift k xs)) (len xs)))

(defun main () (IO Unit)
  (print "Hello, world!"))
; the end
