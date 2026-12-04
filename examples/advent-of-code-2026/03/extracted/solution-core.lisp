;;;; solution-core.provable
;; extracted by canon extract common-lisp from solution-core.provable
(cl:in-package :cl-user)
(defvar *canon-loaded* nil)
(unless (fboundp 'canon-load)
  (defun canon-load (name)
    (let ((p (namestring (merge-pathnames name *load-truename*))))
      (unless (member p *canon-loaded* :test #'string=)
        (push p *canon-loaded*)
        (load p)))))
(cl-user::canon-load "base.lisp")

(cl:defpackage :canon-user
  (:use :common-lisp :canon-prelude)
  (:shadowing-import-from :canon-prelude #:some)
  (:shadow #:append #:nth #:t))
(cl:in-package :canon-user)

;; (deftype Square g t)
(defstruct (g (:constructor make-g ())))
(defmethod canon-size ((x g)) 1)
(defmethod canon= ((a g) (b g)) cl:t)
(defstruct (t (:constructor make-t ())))
(defmethod canon-size ((x t)) 1)
(defmethod canon= ((a t) (b t)) cl:t)
(deftype Square () '(or g t))
(defun canon-show-square (x) (cond ((g-p x) "g") ((t-p x) "t")))

;; (defconstant ex-corners (List (List Square)))
(defun ex-corners () (load-time-value (cons (cons (make-t) (cons (make-g) (cons (make-g) (cons (make-t) nil)))) (cons (cons (make-g) (cons (make-g) (cons (make-g) (cons (make-g) nil)))) (cons (cons (make-g) (cons (make-g) (cons (make-g) (cons (make-g) nil)))) (cons (cons (make-t) (cons (make-g) (cons (make-g) (cons (make-t) nil)))) nil)))) cl:t))

;; (defconstant ex-corners-and-middle (List (List Square)))
(defun ex-corners-and-middle () (load-time-value (cons (cons (make-t) (cons (make-g) (cons (make-g) (cons (make-t) nil)))) (cons (cons (make-g) (cons (make-t) (cons (make-t) (cons (make-g) nil)))) (cons (cons (make-g) (cons (make-t) (cons (make-t) (cons (make-g) nil)))) (cons (cons (make-t) (cons (make-g) (cons (make-g) (cons (make-t) nil)))) nil)))) cl:t))

;; (defun is-tree ((land (List (List Square))) (x Nat) (y Nat)) Bool)
(defun is-tree (land x y) (let ((%mv0 (nth land y))) (cond ((null %mv0) nil) ((some-p %mv0) (let* ((row (some-value %mv0))) (let ((%mv1 (nth row x))) (cond ((null %mv1) nil) ((some-p %mv1) (let* ((sq (some-value %mv1))) (canon= sq (make-t)))))))))))

;; (defun in-range ((land (List (List Square))) (x Nat) (y Nat)) Bool)
(defun in-range (land x y) (let ((%mv2 (nth land y))) (cond ((null %mv2) nil) ((some-p %mv2) (let* ((row (some-value %mv2))) (let ((%mv3 (nth row x))) (cond ((null %mv3) nil) ((some-p %mv3) (let* ((sq (some-value %mv3))) cl:t)))))))))

;; (defun is-corner ((land (List (List Square))) (x Nat) (y Nat) (offset Nat)) Bool)
(defun is-corner (land x y offset) (and (> offset 0) (and (is-tree land x y) (and (is-tree land (+ x offset) y) (and (is-tree land x (+ y offset)) (is-tree land (+ x offset) (+ y offset)))))))

;; (defun count-squares-from-corner ((land (List (List Square))) (x-start Nat) (y-start Nat) (offset Nat) (offset-max Nat) (acc Nat)) Nat)
(defun count-squares-from-corner (land x-start y-start offset offset-max acc) (if (<= offset offset-max) (let ((acc-inc (if (is-corner land x-start y-start offset) 1 0))) (count-squares-from-corner land x-start y-start (+ offset 1) offset-max (+ acc acc-inc))) acc))

;; (defun count-squares-in-row ((land (List (List Square))) (x-start Nat) (y-start Nat) (offset-max Nat) (acc Nat)) Nat)
(defun count-squares-in-row (land x-start y-start offset-max acc) (if (< x-start offset-max) (let ((squares-in-row (count-squares-from-corner land x-start y-start 1 offset-max 0))) (count-squares-in-row land (+ x-start 1) y-start offset-max (+ acc squares-in-row))) acc))

;; (defun count-squares ((land (List (List Square))) (y-start Nat) (offset-max Nat) (acc Nat)) Nat)
(defun count-squares (land y-start offset-max acc) (if (< y-start offset-max) (let ((acc-inc (count-squares-in-row land 0 y-start offset-max 0))) (count-squares land (+ y-start 1) offset-max (+ acc acc-inc))) acc))

