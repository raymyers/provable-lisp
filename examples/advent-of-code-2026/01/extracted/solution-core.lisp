;;;; solution-core.lisp
;; extracted by canon extract common-lisp from solution-core.lisp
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
  (:shadow #:append #:nth))
(cl:in-package :canon-user)

;; (deftype (Entry K V) (entry (key K) (val V)))
(defstruct (entry (:constructor make-entry (key val))) key val)
(defmethod canon-size ((x entry)) (+ 1 (canon-size (entry-key x)) (canon-size (entry-val x))))
(defmethod canon= ((a entry) (b entry)) (and (canon= (entry-key a) (entry-key b)) (canon= (entry-val a) (entry-val b))))
(defun canon-show-entry (show-k show-v x) (cond ((entry-p x) (format nil "(entry~{ ~a~})" (list (funcall show-k (entry-key x)) (funcall show-v (entry-val x)))))))

;; (defun lookup ((k K) (m (List (Entry K V)))) (Maybe V))
(defun lookup (k m) (cond ((null m) nil) ((and (consp m) (entry-p (car m))) (let* ((k2 (entry-key (car m))) (v (entry-val (car m))) (rest% (cdr m))) (if (canon= k k2) (make-some v) (lookup k rest%))))))

;; (defun put ((k K) (v V) (m (List (Entry K V)))) (List (Entry K V)))
(defun put (k v m) (cons (make-entry k v) m))

;; (defun remove-key ((k K) (m (List (Entry K V)))) (List (Entry K V)))
(defun remove-key (k m) (cond ((null m) nil) ((consp m) (let* ((x (car m)) (xs (cdr m))) (cond ((entry-p x) (let* ((xk (entry-key x)) (xv (entry-val x))) (if (canon= xk k) (remove-key k xs) (cons x (remove-key k xs))))))))))

;; (defun upsert-key ((k K) (v V) (m (List (Entry K V)))) (List (Entry K V)))
(defun upsert-key (k v m) (cond ((null m) (cons (make-entry k v) nil)) ((consp m) (let* ((x (car m)) (xs (cdr m))) (cond ((entry-p x) (let* ((xk (entry-key x)) (xv (entry-val x))) (if (canon= xk k) (cons (make-entry k v) xs) (cons x (upsert-key k v xs))))))))))

;; (defun inc-count ((x K) (dict (List (Entry K Nat)))) (List (Entry K Nat)))
(defun inc-count (x dict) (let ((%mv0 (lookup x dict))) (cond ((null %mv0) (put x 1 dict)) ((some-p %mv0) (let* ((count% (some-value %mv0))) (upsert-key x (+ 1 count%) dict))))))

;; (defun counts-by-num ((nums (List Nat)) (acc (List (Entry Nat Nat)))) (List (Entry Nat Nat)))
(defun counts-by-num (nums acc) (cond ((null nums) acc) ((consp nums) (let* ((x (car nums)) (xs (cdr nums))) (counts-by-num xs (inc-count x acc))))))

;; (defun find-key-with-max-value-helper ((cmp (-> V V Bool)) (max-entry (Entry K V)) (dict (List (Entry K V)))) K)
(defun find-key-with-max-value-helper (cmp max-entry dict) (cond ((null dict) (cond ((entry-p max-entry) (let* ((key (entry-key max-entry))) key)))) ((consp dict) (let* ((e (car dict)) (entry-rest (cdr dict))) (cond ((entry-p e) (let* ((k (entry-key e)) (v (entry-val e))) (if (funcall cmp v (cond ((entry-p max-entry) (let* ((val (entry-val max-entry))) val)))) (find-key-with-max-value-helper cmp e entry-rest) (find-key-with-max-value-helper cmp max-entry entry-rest)))))))))

;; (defun find-key-with-max-value ((cmp (-> V V Bool)) (dict (List (Entry K V)))) (Maybe K))
(defun find-key-with-max-value (cmp dict) (cond ((null dict) nil) ((consp dict) (let* ((first-entry (car dict)) (dict-rest (cdr dict))) (make-some (find-key-with-max-value-helper cmp first-entry dict-rest))))))

;; (defun keys-with-top-n-values ((n Nat) (cmp (-> Nat Nat Bool)) (dict (List (Entry Nat Nat)))) (List Nat))
(defun keys-with-top-n-values (n cmp dict) (if (< n 1) nil (let ((maybe-max-key (find-key-with-max-value cmp dict))) (cond ((null maybe-max-key) nil) ((some-p maybe-max-key) (let* ((max-key (some-value maybe-max-key))) (cons max-key (keys-with-top-n-values (max 0 (- n 1)) cmp (remove-key max-key dict)))))))))

;; (defun top-3-items ((li (List Nat))) (List Nat))
(defun top-3-items (li) (keys-with-top-n-values 3 (lambda (x1 x2) (> x1 x2)) (counts-by-num li nil)))

;; (defun bottom-3-items ((li (List Nat))) (List Nat))
(defun bottom-3-items (li) (keys-with-top-n-values 3 (lambda (x1 x2) (< x1 x2)) (counts-by-num li nil)))

