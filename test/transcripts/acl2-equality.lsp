; logic: acl2
; Equational reasoning with hypotheses: the context's equations are closed
; under congruence (ground completion), so an equation whose left side is
; rewritten by another one is still used. Everything is checked by mm0-c.

;; == Substituting into a fact
(defthm cc1 (implies (and (equal (len x) 3) (equal x y)) (equal (len y) 3)))
;=> ok
(defthm cc5 (implies (and (equal (len (cdr x)) a) (equal (cdr x) y)) (equal (len y) a)))
;=> ok
(defthm cc9 (implies (and (equal (len (len x)) y) (equal (len x) x)) (equal (len x) y)))
;=> ok

;; == Chains and shared left sides
(defthm cc2 (implies (and (equal a b) (equal b c) (equal (len c) 5)) (equal (len a) 5)))
;=> ok
(defthm cc3 (implies (and (equal (car x) y) (equal (car x) z)) (equal y z)))
;=> ok
(defthm cc4 (implies (and (equal (len x) (len y)) (equal (len y) (len z))) (equal (len x) (len z))))
;=> ok
(defthm cc6 (implies (and (equal a (len b)) (equal (len c) a)) (equal (len b) (len c))))
;=> ok
(defthm cc7 (implies (and (equal x (cons a b)) (equal y (cons a b))) (equal x y)))
;=> ok
(defthm cc8 (implies (and (equal (len x) x) (equal (len (len x)) (len x))) (equal (len x) x)))
;=> ok
