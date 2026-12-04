#lang provable-lisp
(deftype Color red green (rgb (r Nat) (g Nat) (b Nat)))
(definterface (Show T) (show ((x T)) String))
(defun last ((xs (List Nat))) Nat (match xs (nil 0) ((cons h nil) h) ((cons _ t) (last t))))
