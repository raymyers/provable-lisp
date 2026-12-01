#lang provable-lisp
; Insertion sort over any order: an interface (Order T) and its law O.total.

(defun sorted ((O (Order T)) (xs (List T))) Bool
  (match xs
    ((cons a (cons b t)) (and (O.le a b) (sorted O (cons b t))))
    (_ true)))

(defun count ((x T) (xs (List T))) Nat
  (match xs
    (nil 0)
    ((cons h t) (+ (if (= h x) 1 0) (count x t)))))

(defun insert ((O (Order T)) (x T) (xs (List T))) (List T)
  (match xs
    (nil (list x))
    ((cons h t) (if (O.le x h) (cons x xs) (cons h (insert O x t))))))

(defun isort ((O (Order T)) (xs (List T))) (List T)
  (match xs
    (nil nil)
    ((cons h t) (insert O h (isort O t)))))

(defthm count-insert ((O (Order T)) (x T) (y T) (xs (List T)))
  (= (count x (insert O y xs)) (count x (cons y xs))))

(defthm le-flip ((O (Order T)) (a T) (b T))
  (implies (not (O.le a b)) (O.le b a))
  :hints (("Goal" :use ((:instance O.total (a a) (b b))))))

(defthm sorted-insert ((O (Order T)) (x T) (xs (List T)))
  (implies (sorted O xs) (sorted O (insert O x xs))))

(defthm isort-sorted ((O (Order T)) (xs (List T)))
  (sorted O (isort O xs)))
(defthm isort-count ((O (Order T)) (x T) (xs (List T)))
  (= (count x (isort O xs)) (count x xs)))
