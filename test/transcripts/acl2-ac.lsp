; logic: acl2
; Equalities up to associativity and commutativity: (equal x y) holds when x
; and y are numbers with the same normal form (sums sorted, with x and (- x)
; cancelling; products with sorted factors). Permutative rewrite rules such
; as commutativity are applied only when they make the term smaller (ordered
; rewriting), so proving one does not make the simplifier loop.

;; == Sums and products
(defthm plus-comm (equal (+ a b) (+ b a)))
;=> ok
; plus-comm is now a rewrite rule; it does not loop
(defthm plus-rotate (equal (+ a (+ b c)) (+ c (+ a b))))
;=> ok
(defthm times-rotate (equal (* a (* b c)) (* (* c b) a)))
;=> ok
(defthm cancel (equal (+ x (- x) y) (+ 0 y 0 (- 0))))
;=> ok
(defthm mixed (equal (+ (* a b) c) (+ c (* b a))))
;=> ok
(defthm neg-sum (equal (- (+ a b)) (+ (- b) (- a))))
;=> ok
(defthm constants (equal (+ 1 2 x) (+ x 3)))
;=> ok
; (+ n 0) is (fix n): equal to n only for a number
(defthm plus-0 (implies (natp n) (equal (+ n 0) n)))
;=> ok
(defthm plus-0-any (equal (+ n 0) n))
;=> error

;; == With recursive functions
; sum-list always returns a number (a type prescription, proved at definition)
(defun sum-list (x) (if (consp x) (+ (car x) (sum-list (cdr x))) 0))
;=> ok
(defthm sum-list-comm (equal (+ (sum-list x) (sum-list y)) (+ (sum-list y) (sum-list x))))
;=> ok
(defun app (x y) (if (consp x) (cons (car x) (app (cdr x) y)) y))
;=> ok
(defthm sum-list-app (equal (sum-list (app x y)) (+ (sum-list x) (sum-list y))))
;=> ok
