#lang provable-lisp
; Run-length encoding: decode undoes encode, and encode makes well-formed runs.

(deftype Run (run (count Nat) (item Nat)))
(defun repeat ((n Nat) (x Nat)) (List Nat)
  (if (= n 0) nil (cons x (repeat (- n 1) x))))
(defun decode ((rs (List Run))) (List Nat)
  (match rs
    (nil nil)
    ((cons (run n x) t) (append (repeat n x) (decode t)))))
(defun runs-ok ((rs (List Run))) Bool
  (match rs
    ((cons (run n x) (cons (run m y) t))
     (and (> n 0) (not (= x y)) (runs-ok (cons (run m y) t))))
    ((cons (run n _) nil) (> n 0))
    (nil true)))
(defun push ((x Nat) (rs (List Run))) (List Run)
  (match rs
    ((cons (run n y) t) (if (= x y) (cons (run (+ n 1) y) t) (cons (run 1 x) rs)))
    (nil (cons (run 1 x) nil))))
(defun encode ((xs (List Nat))) (List Run)
  (match xs (nil nil) ((cons h t) (push h (encode t)))))
(defthm decode-push ((x Nat) (rs (List Run)))
  (= (decode (push x rs)) (cons x (decode rs)))
  :hints (("Goal" :cases (rs))))
(defthm ok-push ((x Nat) (rs (List Run)))
  (implies (runs-ok rs) (runs-ok (push x rs))))
(in-theory (disable push))
(defthm decode-encode ((xs (List Nat))) (= (decode (encode xs)) xs))
(defthm encode-ok ((xs (List Nat))) (runs-ok (encode xs)))
