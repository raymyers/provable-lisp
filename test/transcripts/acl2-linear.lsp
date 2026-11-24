; logic: acl2
; Linear arithmetic: a goal (< x y) is proved from the hypotheses (< a b),
; (<= a b), (equal a b) and (<= 0 (acl2-count u)) by a Farkas combination,
; found by Fourier-Motzkin elimination and checked by mm0-c.

;; == Orders
(defthm lt-trans (implies (and (< a b) (< b c)) (< a c)))
;=> ok
(defthm le-lt-trans (implies (and (<= a b) (< b c)) (< a c)))
;=> ok
(defthm le-antisym-ish (implies (and (<= a b) (<= b a)) (not (< a b))))
;=> ok
(defthm lt-asym (implies (< a b) (not (< b a))))
;=> ok

;; == Sums and constants
(defthm lt-succ (< x (+ 1 x)))
;=> ok
(defthm shift (implies (and (< a b) (< (+ b 2) c)) (< (+ a 2) c)))
;=> ok
(defthm bounds (implies (and (< a 3) (< b 4)) (< (+ a b) 7)))
;=> ok
(defthm three-vars (implies (and (<= x y) (<= y z) (< z (+ x 1))) (< (- z y) 1)))
;=> ok
(defthm pos-sum (implies (and (< 0 a) (< 0 b)) (< a (+ a b))))
;=> ok
(defthm natp-sum (implies (and (natp x) (natp y)) (<= x (+ x y))))
;=> ok
(defthm with-equal (implies (and (equal a (+ b 1)) (< b c)) (< a (+ c 1))))
;=> ok

;; == Sizes
(defthm count-plus (< (acl2-count x) (+ 1 (acl2-count x) (acl2-count y))))
;=> ok
(defthm count-sum (<= (acl2-count y) (+ (acl2-count x) (acl2-count y))))
;=> ok

;; == The rationals
; (< a b) and (< b c) give (< (+ a 1) c) only for integers (a=0, b=1/2, c=1
; is a counterexample over the rationals); for integers, (< a b) is tightened
; to (<= (+ a 1) b) by INTEGERP_discrete
(defthm int-only (implies (and (integerp a) (integerp b) (integerp c) (< a b) (< b c)) (< (+ a 1) c)))
;=> ok
(defthm not-int (implies (and (rationalp a) (rationalp b) (rationalp c) (< a b) (< b c)) (< (+ a 1) c)))
;=> error
