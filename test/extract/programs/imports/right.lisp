#lang provable-lisp
(import "core.lisp")
(defun brightness ((c Color)) Nat (match c (red 1) (green 2) ((rgb r g b) (+ r (+ g b)))))
