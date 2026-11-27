(in-package "ACL2")

; AVL tree operations. Heights are computed with HT (from SPEC.lisp) when
; building nodes, so the stored height is always correct.

(defun mk (l k v r)
  (bin (+ 1 (max (ht l) (ht r))) l k v r))

; l is too high: rotate right
(defun rot-r (l k v r)
  (let ((ll (bin-l l)) (lr (bin-r l)))
    (if (<= (ht lr) (ht ll))
        (mk ll (bin-k l) (bin-v l) (mk lr k v r))
      (mk (mk ll (bin-k l) (bin-v l) (bin-l lr))
          (bin-k lr) (bin-v lr)
          (mk (bin-r lr) k v r)))))

; r is too high: rotate left
(defun rot-l (l k v r)
  (let ((rl (bin-l r)) (rr (bin-r r)))
    (if (<= (ht rl) (ht rr))
        (mk (mk l k v rl) (bin-k r) (bin-v r) rr)
      (mk (mk l k v (bin-l rl))
          (bin-k rl) (bin-v rl)
          (mk (bin-r rl) (bin-k r) (bin-v r) rr)))))

(defun bal (l k v r)
  (cond ((< (+ 1 (ht r)) (ht l)) (rot-r l k v r))
        ((< (+ 1 (ht l)) (ht r)) (rot-l l k v r))
        (t (mk l k v r))))

(defun store-get (k tr)
  (cond ((atom tr) nil)
        ((< k (bin-k tr)) (store-get k (bin-l tr)))
        ((equal k (bin-k tr)) (opt (bin-v tr)))
        (t (store-get k (bin-r tr)))))

(defun store-put (k v tr)
  (cond ((atom tr) (mk nil k v nil))
        ((< k (bin-k tr))
         (bal (store-put k v (bin-l tr)) (bin-k tr) (bin-v tr) (bin-r tr)))
        ((equal k (bin-k tr)) (mk (bin-l tr) k v (bin-r tr)))
        (t (bal (bin-l tr) (bin-k tr) (bin-v tr) (store-put k v (bin-r tr))))))

; the leftmost entry, and the tree without it
(defun tmin (tr)
  (cond ((atom tr) nil)
        ((atom (bin-l tr)) (entry (bin-k tr) (bin-v tr)))
        (t (tmin (bin-l tr)))))

(defun del-min (tr)
  (cond ((atom tr) nil)
        ((atom (bin-l tr)) (bin-r tr))
        (t (bal (del-min (bin-l tr)) (bin-k tr) (bin-v tr) (bin-r tr)))))

(defun store-del (k tr)
  (cond ((atom tr) nil)
        ((< k (bin-k tr))
         (bal (store-del k (bin-l tr)) (bin-k tr) (bin-v tr) (bin-r tr)))
        ((equal k (bin-k tr))
         (cond ((atom (bin-l tr)) (bin-r tr))
               ((atom (bin-r tr)) (bin-l tr))
               (t (bal (bin-l tr)
                       (car (tmin (bin-r tr))) (cdr (tmin (bin-r tr)))
                       (del-min (bin-r tr))))))
        (t (bal (bin-l tr) (bin-k tr) (bin-v tr) (store-del k (bin-r tr))))))

(defun to-list (tr)
  (if (atom tr)
      nil
    (append (to-list (bin-l tr))
            (cons (entry (bin-k tr) (bin-v tr)) (to-list (bin-r tr))))))

; add an entry after all others (rightmost), rebalancing
(defun snoc-tree (k v tr)
  (if (atom tr)
      (mk nil k v nil)
    (bal (bin-l tr) (bin-k tr) (bin-v tr) (snoc-tree k v (bin-r tr)))))

(defun from-list-acc (m acc)
  (if (atom m)
      acc
    (from-list-acc (cdr m) (snoc-tree (car (car m)) (cdr (car m)) acc))))

(defun from-list (m) (from-list-acc m nil))
