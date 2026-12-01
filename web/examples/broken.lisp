#lang provable-lisp
; A theorem that is false: the tester finds a counterexample before the
; prover runs. And one the prover cannot do alone: hover its marker for the
; key checkpoint, then try the lemma suggested in the comment.
(defun app ((xs (List A)) (ys (List A))) (List A)
  (match xs (nil ys) ((cons h t) (cons h (app t ys)))))

(defun length ((xs (List A))) Nat
  (match xs (nil 0) ((cons _ t) (+ 1 (length t)))))

(defthm app-comm ((xs (List A)) (ys (List A)))
  (= (app xs ys) (app ys xs)))

(defun rv ((xs (List A)) (acc (List A))) (List A)
  (match xs (nil acc) ((cons h t) (rv t (cons h acc)))))

; (defthm length-rv ((xs (List A)) (acc (List A)))
;   (= (length (rv xs acc)) (+ (length xs) (length acc))))

(defthm length-rv-nil ((xs (List A)))
  (= (length (rv xs nil)) (length xs)))
