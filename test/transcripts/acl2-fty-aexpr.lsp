; logic: acl2
; An expression language as an FTY sum type: a recursive DEFTAGSUM, an
; evaluator and a transformation written against the generated constructors,
; accessors and AEXPR-CASE, and proofs that use the generated theorems.
; Everything is checked by mm0-c.

;; == The type
(include-book "centaur/fty/top")
;=> ok
(deftagsum aexpr
  (:num ((val natp)))
  (:var ((name symbolp)))
  (:plus ((left aexpr) (right aexpr)))
  (:times ((left aexpr) (right aexpr))))
;=> ok
(aexpr-plus (aexpr-num 2) (aexpr-var 'x))
;=> (:PLUS (:NUM 2) (:VAR X))
(aexpr-p (aexpr-times (aexpr-num 2) (aexpr-var 'x)))
;=> T
(aexpr-p '(:plus (:num 2) (:var "x")))
;=> NIL
(aexpr-fix '(:plus (:num 2) (:var "x")))
;=> (:PLUS (:NUM 2) (:VAR NIL))
(aexpr-plus->left (aexpr-num 7))
;=> (:NUM 0)

;; == An evaluator
(defun lookup (name env)
  (cond ((atom env) 0)
        ((equal (car (car env)) name) (nfix (cdr (car env))))
        (t (lookup name (cdr env)))))
;=> ok
(defun aexpr-eval (x env)
  (declare (xargs :measure (aexpr-count x)))
  (aexpr-case x
    :num (aexpr-num->val x)
    :var (lookup (aexpr-var->name x) env)
    :plus (+ (aexpr-eval (aexpr-plus->left x) env) (aexpr-eval (aexpr-plus->right x) env))
    :times (* (aexpr-eval (aexpr-times->left x) env) (aexpr-eval (aexpr-times->right x) env))))
;=> ok
(aexpr-eval (aexpr-plus (aexpr-num 2) (aexpr-plus (aexpr-var 'x) (aexpr-var 'y))) '((x . 5) (y . 1)))
;=> 8

;; == Swapping operands preserves the value
(defun aexpr-mirror (x)
  (declare (xargs :measure (aexpr-count x)))
  (aexpr-case x
    :num (aexpr-fix x)
    :var (aexpr-fix x)
    :plus (aexpr-plus (aexpr-mirror (aexpr-plus->right x)) (aexpr-mirror (aexpr-plus->left x)))
    :times (aexpr-times (aexpr-mirror (aexpr-times->right x)) (aexpr-mirror (aexpr-times->left x)))))
;=> ok
(aexpr-mirror (aexpr-plus (aexpr-num 2) (aexpr-var 'x)))
;=> (:PLUS (:VAR X) (:NUM 2))
(defthm aexpr-p-of-aexpr-mirror (aexpr-p (aexpr-mirror x)))
;=> ok
(defthm aexpr-eval-of-mirror
  (equal (aexpr-eval (aexpr-mirror x) env) (aexpr-eval x env)))
;=> ok
; with no type hypothesis: on a non-expression, mirror twice is its fix
(defthm aexpr-mirror-mirror
  (equal (aexpr-mirror (aexpr-mirror x)) (aexpr-fix x)))
;=> ok
