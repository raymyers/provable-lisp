#lang provable-lisp
; rev-rev needs no helper lemma: the prover inducts, eliminates destructors,
; fertilizes with the induction hypothesis, generalizes and inducts again.
(defun app ((xs (List A)) (ys (List A))) (List A)
  (match xs (nil ys) ((cons h t) (cons h (app t ys)))))

(defun rev ((xs (List A))) (List A)
  (match xs (nil nil) ((cons h t) (app (rev t) (list h)))))

(defthm rev-rev ((xs (List A)))
  (= (rev (rev xs)) xs))
