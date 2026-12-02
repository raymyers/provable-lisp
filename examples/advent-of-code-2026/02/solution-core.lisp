#lang provable-lisp

(deftype Color
  r o y g b v)

(defun color-to-idx ((color Color)) Nat
  (match color (r 0) (o 1) (y 2) (g 3) (b 4) (v 5)))

(defun distance-to-advance ((current Color) (next Color)) Nat
  (let ((cur-idx (color-to-idx current)) (next-idx (color-to-idx next)))
       (if (> next-idx cur-idx)
           (- next-idx cur-idx)
           (- (+ 6 next-idx) cur-idx))))

(defthm distance-test-r2o ()
  (= (distance-to-advance r o) 1))

(defthm distance-test-r2r ()
  (= (distance-to-advance r r) 6))

(defthm distance-test-o2b ()
  (= (distance-to-advance o b) 3))


(defthm distance-test-b2v ()
  (= (distance-to-advance b v) 1))

(defthm distance-test-v2b ()
  (= (distance-to-advance v b) 5))

(defthm distance-test-color-to-itself ((c Color))
  (= (distance-to-advance c c) 6))

(defun program-distance-helper ((current Color) (waypoints (List Color)) (acc Nat)) Nat
  (match waypoints
         (nil acc)
         ((cons w ws)
          (program-distance-helper w ws (+ acc (distance-to-advance current w))))))

(defun program-distance ((waypoints (List Color))) Nat
  (program-distance-helper r waypoints 0))

(defthm program-distance-test-obbvb ()
  (= (program-distance (list o b b v b)) 16))

(defthm program-distance-test-roygbv ()
  (= (program-distance (list r o y g b v)) 11))

(defthm program-distance-test-vbgyor ()
  (= (program-distance (list v b g y o r)) 30))

(defthm program-distance-test-vvvvvv ()
  (= (program-distance (list v v v v v v)) 35))

(defun max-to-front ((cmp (-> E E Bool)) (li (List E))) (List E)
  (match li
         (nil nil)
         ((cons x xs)
          (match (max-to-front cmp xs)
                 (nil li)
                 ((cons xs-max xs-rest)
                  (if (cmp xs-max x)
                      (cons xs-max (cons x xs-rest))
                      (cons x (cons xs-max xs-rest))))))))

;; bug
;; (defthm max-to-front-test ()
;;   (= (max-to-front > (list 1 2 3)) (list 3 1 2)))

(deftest max-to-front-test ()
   (= (max-to-front > (list 1 2 3)) (list 3 1 2)))


(defun max-distance-perm ((current Color) (waypoints (List Color))) (List Color)
  (let ((perm (max-to-front
                  (fn (a b) (> (distance-to-advance current a) (distance-to-advance current b)))
                  waypoints)))
    (match perm
           (nil nil)
           ((cons p ps)
            (cons p (max-distance-perm p ps))))))

(deftest  max-distance-perm-example-1 ()
  (= (program-distance (max-distance-perm r (list v r v b v g))) 33))

(deftest  max-distance-perm-example-2-groovyyoyo ()
  (= (program-distance (max-distance-perm r (list g r o o v y y o y o))) 55))

(deftest  max-distance-perm-example-3-roygbvroygbvroygbv ()
  (= (program-distance (max-distance-perm r (list r o y g b v r o y g b v r o y g b v))) 103))
