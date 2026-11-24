; logic: acl2
;
; The teaching example: define the natural numbers yourself (Peano style,
; z and (s n) as conses), define addition on them by structural recursion,
; and prove its properties by induction.

;; == Peano naturals
(defun pnatp (x)
  "z, or (s . n) for a Peano natural n."
  (if (consp x)
      (and (equal (car x) 's) (pnatp (cdr x)))
      (equal x 'z)))
;=> ok
(defun succ (n) (cons 's n))
;=> ok
(pnatp (succ (succ 'z)))
;=> T
(pnatp '(s s . 7))
;=> NIL

;; == Addition
(defun add (x y)
  (if (consp x)
      (succ (add (cdr x) y))
      y))
;=> ok
(add (succ (succ 'z)) (succ 'z))
;=> (S S S . Z)

;; == Associativity of add
(defthm add-assoc
  (equal (add (add x y) z) (add x (add y z))))
;=> ok

;; == More properties
(defthm add-z-right
  (implies (pnatp x) (equal (add x 'z) x)))
;=> ok
(defthm add-succ-right
  (equal (add x (succ y)) (succ (add x y))))
;=> ok
(defthm pnatp-add
  (implies (and (pnatp x) (pnatp y)) (pnatp (add x y))))
;=> ok
(defthm add-comm
  (implies (and (pnatp x) (pnatp y)) (equal (add x y) (add y x))))
;=> ok
