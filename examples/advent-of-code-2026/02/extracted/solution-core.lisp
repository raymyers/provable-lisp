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

;; (deftype Color r o y g b v)
(defstruct (r (:constructor make-r ())))
(defmethod canon-size ((x r)) 1)
(defmethod canon= ((a r) (b r)) t)
(defstruct (o (:constructor make-o ())))
(defmethod canon-size ((x o)) 1)
(defmethod canon= ((a o) (b o)) t)
(defstruct (y (:constructor make-y ())))
(defmethod canon-size ((x y)) 1)
(defmethod canon= ((a y) (b y)) t)
(defstruct (g (:constructor make-g ())))
(defmethod canon-size ((x g)) 1)
(defmethod canon= ((a g) (b g)) t)
(defstruct (b (:constructor make-b ())))
(defmethod canon-size ((x b)) 1)
(defmethod canon= ((a b) (b b)) t)
(defstruct (v (:constructor make-v ())))
(defmethod canon-size ((x v)) 1)
(defmethod canon= ((a v) (b v)) t)
(deftype Color () '(or r o y g b v))
(defun canon-show-color (x) (cond ((r-p x) "r") ((o-p x) "o") ((y-p x) "y") ((g-p x) "g") ((b-p x) "b") ((v-p x) "v")))

;; (defun color-to-idx ((color Color)) Nat)
(defun color-to-idx (color) (cond ((r-p color) 0) ((o-p color) 1) ((y-p color) 2) ((g-p color) 3) ((b-p color) 4) ((v-p color) 5)))

;; (defun distance-to-advance ((current Color) (next Color)) Nat)
(defun distance-to-advance (current next) (let ((cur-idx (color-to-idx current))) (let ((next-idx (color-to-idx next))) (if (> next-idx cur-idx) (max 0 (- next-idx cur-idx)) (max 0 (- (+ 6 next-idx) cur-idx))))))

;; (defun program-distance-helper ((current Color) (waypoints (List Color)) (acc Nat)) Nat)
(defun program-distance-helper (current waypoints acc) (cond ((null waypoints) acc) ((consp waypoints) (let* ((w (car waypoints)) (ws (cdr waypoints))) (program-distance-helper w ws (+ acc (distance-to-advance current w)))))))

;; (defun program-distance ((waypoints (List Color))) Nat)
(defun program-distance (waypoints) (program-distance-helper (make-r) waypoints 0))

;; (defun max-to-front ((cmp (-> E E Bool)) (li (List E))) (List E))
(defun max-to-front (cmp li) (cond ((null li) nil) ((consp li) (let* ((x (car li)) (xs (cdr li))) (let ((%mv0 (max-to-front cmp xs))) (cond ((null %mv0) li) ((consp %mv0) (let* ((xs-max (car %mv0)) (xs-rest (cdr %mv0))) (if (funcall cmp xs-max x) (cons xs-max (cons x xs-rest)) (cons x (cons xs-max xs-rest)))))))))))

;; (defun max-distance-perm ((current Color) (waypoints (List Color))) (List Color))
(defun max-distance-perm (current waypoints) (let ((perm (max-to-front (lambda (a b) (> (distance-to-advance current a) (distance-to-advance current b))) waypoints))) (cond ((null perm) nil) ((consp perm) (let* ((p (car perm)) (ps (cdr perm))) (cons p (max-distance-perm p ps)))))))

