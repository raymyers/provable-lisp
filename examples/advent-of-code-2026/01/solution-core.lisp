#lang provable-lisp

(deftype (Entry K V) (entry (key K) (val V)))

(defalias (Dict K V) (List (Entry K V)))

(defun lookup ((k K) (m (Dict K V))) (Maybe V)
  (match m
    (nil none)
    ((cons (entry k2 v) rest) (if (= k k2) (some v) (lookup k rest)))))

(defun put ((k K) (v V) (m (Dict K V))) (Dict K V)
  (cons (entry k v) m))

(defun remove-key ((k K) (m (Dict K V))) (Dict K V)
  (match m
         (nil nil)
         ((cons x xs)
          (match x
                ((entry xk xv)
                  (if (= xk k)
                      (remove-key k xs)
                      (cons x (remove-key k xs))))))))


(defun upsert-key ((k K) (v V) (m (Dict K V))) (Dict K V)
  (match m
         (nil (list (entry k v)))
         ((cons x xs)
          (match x
                ((entry xk xv)
                  (if (= xk k)
                      (cons (entry k v) xs)
                      (cons x (upsert-key k v xs))))))))

(defthm lookup-put-same ((k K) (v V) (m (Dict K V)))
  (= (lookup k (put k v m)) (some v)))

(defthm lookup-put-other ((k K) (j K) (v V) (m (Dict K V)))
  (implies (not (= j k)) (= (lookup j (put k v m)) (lookup j m))))

(in-theory (disable put))

(defun inc-count ((x K) (dict (Dict K Nat))) (Dict K Nat)
  (match (lookup x dict)
          (none (put x 1 dict))
          ((some count) (upsert-key x (+ 1 count) dict))))

(defun counts-by-num ((nums (List Nat)) (acc (Dict Nat Nat))) (Dict Nat Nat)
  (match nums
         (nil acc)
         ((cons x xs) (counts-by-num xs (inc-count x acc)))))

(defun find-key-with-max-value-helper ((cmp (-> V V Bool))
                                       (max-entry (Entry K V))
                                       (dict (Dict K V))) K
  (match dict
         (nil (get max-entry :key))
         ((cons e entry-rest)
          (match e
                 ((entry k v)
                  (if (cmp v (get max-entry :val ))
                      (find-key-with-max-value-helper cmp e entry-rest)
                      (find-key-with-max-value-helper cmp max-entry entry-rest)))))))

(defun find-key-with-max-value ((cmp (-> V V Bool)) (dict (Dict K V))) (Maybe K)
  (match dict
    (nil none)
    ((cons first-entry dict-rest)
      (some (find-key-with-max-value-helper cmp first-entry dict-rest)))))


(defthm counts-by-num-test-1 ()
  (= (lookup 1 (counts-by-num (list 1 1) nil))
     (some 2)))

(defthm counts-by-num-test-2 ()
  (= (find-key-with-max-value > (counts-by-num (list 1 2 1 3 3 3) nil))
     (some 3)))

;; (let ((dict (counts-by-num li nil)))

(defun keys-with-top-n-values ((n Nat) (cmp (-> Nat Nat Bool)) (dict (Dict Nat Nat))) (List Nat)
  (if (< n 1)
     nil
     (let ((maybe-max-key (find-key-with-max-value cmp dict)))
          (match maybe-max-key
                (none nil)
                ((some max-key)
                 (cons max-key
                       (keys-with-top-n-values
                        (- n 1)
                        cmp
                        (remove-key max-key dict)))))))
  )

(defun top-3-items ((li (List Nat))) (List Nat)
  (keys-with-top-n-values 3 > (counts-by-num li nil)))

(defthm top-3-items-test-1 ()
  (= (top-3-items (list 1 2 1 3 3 3))
     (list 3 1 2)))

(defun bottom-3-items ((li (List Nat))) (List Nat)
  (keys-with-top-n-values 3 < (counts-by-num li nil)))

(defthm bottom-3-items-test-1 ()
  (= (bottom-3-items (list 1 2 1 3 3 3))
     (list 2 1 3)))
