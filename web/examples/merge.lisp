#lang provable-lisp
; Merging two ordered lists keeps them ordered and keeps every element.

(defun ordered ((xs (List Nat))) Bool
  (match xs
    ((cons a (cons b t)) (and (<= a b) (ordered (cons b t))))
    (_ true)))
(defun occ ((x Nat) (xs (List Nat))) Nat
  (match xs (nil 0) ((cons h t) (if (= h x) (+ 1 (occ x t)) (occ x t)))))
(defun merge ((xs (List Nat)) (ys (List Nat))) (List Nat)
  (match xs
    (nil ys)
    ((cons a s)
      (match ys
        (nil xs)
        ((cons b t) (if (<= a b) (cons a (merge s ys)) (cons b (merge xs t))))))))
(defun lb ((a Nat) (xs (List Nat))) Bool
  (match xs (nil true) ((cons h t) (<= a h))))
(defthm lb-merge ((a Nat) (xs (List Nat)) (ys (List Nat)))
  (implies (and (lb a xs) (lb a ys)) (lb a (merge xs ys))))
(defthm ordered-cons ((a Nat) (l (List Nat)))
  (= (ordered (cons a l)) (and (lb a l) (ordered l)))
  :hints (("Goal" :cases (l)))
  :rule-classes nil)
(defthm merge-ordered ((xs (List Nat)) (ys (List Nat)))
  (implies (and (ordered xs) (ordered ys)) (ordered (merge xs ys)))
  :hints (("Goal" :induct (merge xs ys))))
(defthm merge-occ ((x Nat) (xs (List Nat)) (ys (List Nat)))
  (= (occ x (merge xs ys)) (+ (occ x xs) (occ x ys)))
  :hints (("Goal" :induct (merge xs ys))))
