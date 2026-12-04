;;;; base.lisp
;; extracted by canon extract common-lisp from base.lisp
(cl:in-package :cl-user)
(defpackage :canon-prelude
  (:use :common-lisp)
  (:shadow #:some)
  (:export #:some #:make-some #:some-p #:some-value #:unit #:make-unit #:unit-p
           #:canon= #:canon-size #:canon-default
           #:canon-show-int #:canon-show-bool #:canon-show-string #:canon-show-unit
           #:canon-show-list #:canon-show-maybe #:canon-show-any))
(in-package :canon-prelude)

;; (some x) is a struct, none is nil; unit is a struct
(defstruct (some (:constructor make-some (value))) value)
(defstruct (unit (:constructor make-unit ())))

;; Canon's =: structural, strings with case (a method per extracted struct)
(defgeneric canon= (a b))
(defmethod canon= (a b) (eql a b))
(defmethod canon= ((a number) (b number)) (= a b))
(defmethod canon= ((a string) (b string)) (string= a b))
(defmethod canon= ((a cons) (b cons)) (and (canon= (car a) (car b)) (canon= (cdr a) (cdr b))))
(defmethod canon= ((a some) (b some)) (canon= (some-value a) (some-value b)))
(defmethod canon= ((a unit) (b unit)) t)

;; size: constructors count 1, numbers, Bools and strings 0 (a method per
;; extracted struct; nil counts as the empty list's constructor)
(defgeneric canon-size (x))
(defmethod canon-size (x) 0)
(defmethod canon-size ((x null)) 1)
(defmethod canon-size ((x cons)) (+ 1 (canon-size (car x)) (canon-size (cdr x))))
(defmethod canon-size ((x some)) (+ 1 (canon-size (some-value x))))
(defmethod canon-size ((x unit)) 1)

;; (?? m d)
(defun canon-default (m d) (if (some-p m) (some-value m) d))

;; values shown as canon run prints them, by type
(defun canon-show-int (x) (format nil "~d" x))
(defun canon-show-bool (x) (if x "true" "false"))
(defun canon-show-unit (x) (declare (ignore x)) "unit")
(defun canon-show-string (s)
  (with-output-to-string (o)
    (write-char #\" o)
    (loop for c across s
          for k = (char-code c)
          do (case c
               (#\" (write-string "\\\"" o))
               (#\\ (write-string "\\\\" o))
               (#\Newline (write-string "\\n" o))
               (#\Return (write-string "\\r" o))
               (#\Tab (write-string "\\t" o))
               (#\Backspace (write-string "\\b" o))
               (#\Page (write-string "\\f" o))
               (t (if (< k 32) (format o "\\u~4,'0x" k) (write-char c o)))))
    (write-char #\" o)))
(defun canon-show-list (show xs)
  (if (null xs) "nil" (format nil "(list~{ ~a~})" (mapcar show xs))))
(defun canon-show-maybe (show m)
  (if (some-p m) (format nil "(some ~a)" (funcall show (some-value m))) "none"))
(defun canon-show-any (x) (format nil "~a" x))

(cl:defpackage :canon-user
  (:use :common-lisp :canon-prelude)
  (:shadowing-import-from :canon-prelude #:some)
  (:shadow #:append #:nth #:t))
(cl:in-package :canon-user)

;; (definterface (Order T) (le ((a T) (b T)) Bool))
(defstruct Order le)

;; (defimpl NatOrder (Order Nat))
(defun NatOrder () (make-Order :le #'NatOrder.le))

;; (defun len ((xs (List A))) Nat)
(defun len (xs) (cond ((null xs) 0) ((consp xs) (let* ((t% (cdr xs))) (+ 1 (len t%))))))

;; (defun append ((xs (List A)) (ys (List A))) (List A))
(defun append (xs ys) (cond ((null xs) ys) ((consp xs) (let* ((h (car xs)) (t% (cdr xs))) (cons h (append t% ys))))))

;; (defun all ((p (-> A Bool)) (xs (List A))) Bool)
(defun all (p xs) (cond ((null xs) cl:t) ((consp xs) (let* ((h (car xs)) (t% (cdr xs))) (and (funcall p h) (all p t%))))))

;; (defun nth ((xs (List A)) (i Nat)) (Maybe A))
(defun nth (xs i) (cond ((null xs) nil) ((consp xs) (let* ((h (car xs)) (t% (cdr xs))) (if (= i 0) (make-some h) (nth t% (max 0 (- i 1))))))))

;; (defun NatOrder.le ((a Nat) (b Nat)) Bool)
(defun NatOrder.le (a b) (<= a b))

