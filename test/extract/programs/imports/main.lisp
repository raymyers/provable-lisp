#lang provable-lisp
#extract common-lisp
(import "left.lisp")
(import "right.lisp")
(defun main () (IO Unit)
  (let ((a (print (describe ColorShow green)))
        (b (print (brightness (rgb 1 2 3))))
        (c (print (last (list 4 5 6)))))
    (print (rgb 0 0 (brightness red)))))
