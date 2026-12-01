#lang provable-lisp
; Base: the standard library every Provable Lisp file sees.
; List, Maybe, Unit, Nat, Int, Bool and String are built in.

(defun len ((xs (List A))) Nat
  (match xs
    (nil 0)
    ((cons _ t) (+ 1 (len t)))))

(defun append ((xs (List A)) (ys (List A))) (List A)
  (match xs
    (nil ys)
    ((cons h t) (cons h (append t ys)))))

(defun all ((p (-> A Bool)) (xs (List A))) Bool
  (match xs
    (nil true)
    ((cons h t) (and (p h) (all p t)))))

(defun nth ((xs (List A)) (i Nat)) (Maybe A)
  (match xs
    (nil none)
    ((cons h t) (if (= i 0) (some h) (nth t (- i 1))))))

(definterface (Order T)
  (le ((a T) (b T)) Bool)
  (defprop total ((a T) (b T)) (or (le a b) (le b a)))
  (defprop trans ((a T) (b T) (c T))
    (implies (and (le a b) (le b c)) (le a c))))

(defimpl NatOrder (Order Nat)
  (le ((a Nat) (b Nat)) Bool (<= a b)))
