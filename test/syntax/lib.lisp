#lang provable-lisp
; Imported by both all.sexpr.lisp and all.pythonic.lisp: a file's own #lang
; line says how it is written, whatever imports it.
(defun app ((xs (List A)) (ys (List A))) (List A)
  (match xs (nil ys) ((cons h t) (cons h (app t ys)))))
