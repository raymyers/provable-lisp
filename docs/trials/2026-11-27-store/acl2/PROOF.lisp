(in-package "ACL2")

; ---------------------------------------------------------------------------
; basic shape

(defthm treep-mk
  (implies (and (treep l) (treep r) (natp k) (natp v))
           (treep (mk l k v r))))

(defthm treep-bal
  (implies (and (treep l) (treep r) (natp k) (natp v))
           (treep (bal l k v r))))

(in-theory (disable mk bal))

(defthm treep-store-put
  (implies (and (treep tr) (natp k) (natp v))
           (treep (store-put k v tr))))

(defthm tmin-entryp
  (implies (and (treep tr) (consp tr))
           (and (natp (car (tmin tr))) (natp (cdr (tmin tr)))))
  :rule-classes ((:rewrite) (:type-prescription :corollary (implies (and (treep tr) (consp tr)) (natp (car (tmin tr)))))
                 (:type-prescription :corollary (implies (and (treep tr) (consp tr)) (natp (cdr (tmin tr)))))))

(defthm treep-del-min
  (implies (treep tr) (treep (del-min tr))))

(defthm treep-store-del
  (implies (treep tr) (treep (store-del k tr))))

; ---------------------------------------------------------------------------
; in-order lists

(defthm to-list-mk
  (equal (to-list (mk l k v r))
         (append (to-list l) (cons (cons k v) (to-list r))))
  :hints (("Goal" :in-theory (enable mk))))

(defthm append-assoc
  (equal (append (append a b) c) (append a (append b c))))

(defthm ht-zero-atom
  (implies (not (consp x)) (equal (ht x) 0)))

(defthm to-list-bal
  (equal (to-list (bal l k v r))
         (append (to-list l) (cons (cons k v) (to-list r))))
  :hints (("Goal" :in-theory (enable bal))))

(defthm true-listp-to-list (true-listp (to-list tr)))

(defun keys-lt (m x)
  (if (atom m) t (and (< (car (car m)) x) (keys-lt (cdr m) x))))

(defun keys-gt (m x)
  (if (atom m) t (and (> (car (car m)) x) (keys-gt (cdr m) x))))

(defthm keys-lt-append
  (equal (keys-lt (append a b) x) (and (keys-lt a x) (keys-lt b x))))

(defthm keys-gt-append
  (equal (keys-gt (append a b) x) (and (keys-gt a x) (keys-gt b x))))

(defthm keys-lt-to-list
  (equal (keys-lt (to-list tr) x) (all-lt tr x)))

(defthm keys-gt-to-list
  (equal (keys-gt (to-list tr) x) (all-gt tr x)))

(defthm keys-lt-trans
  (implies (and (keys-lt m x) (<= x y)) (keys-lt m y)))

(defthm keys-gt-trans
  (implies (and (keys-gt m x) (<= y x)) (keys-gt m y)))

; ---------------------------------------------------------------------------
; get

(defthm mget-append
  (equal (mget k (append a b))
         (if (mget k a) (mget k a) (mget k b))))

(defthm mget-keys-lt
  (implies (and (keys-lt a x) (<= x k)) (not (mget k a))))

(defthm mget-keys-gt
  (implies (and (keys-gt a x) (<= k x)) (not (mget k a))))

(defthm mget-all-lt
  (implies (and (all-lt tr x) (<= x k)) (not (mget k (to-list tr))))
  :hints (("Goal" :use (:instance mget-keys-lt (a (to-list tr))))))

(defthm mget-all-gt
  (implies (and (all-gt tr x) (<= k x)) (not (mget k (to-list tr))))
  :hints (("Goal" :use (:instance mget-keys-gt (a (to-list tr))))))

(defthm get-model
  (implies (and (natp k) (treep tr) (bst tr))
           (equal (store-get k tr) (mget k (to-list tr)))))

; ---------------------------------------------------------------------------
; put

(defthm mput-append-before
  (implies (< k (car e))
           (equal (mput k v (append a (cons e b)))
                  (append (mput k v a) (cons e b)))))

(defthm mput-append-after
  (implies (and (keys-lt a x) (<= x k))
           (equal (mput k v (append a c)) (append a (mput k v c)))))

(defthm mput-all-lt
  (implies (and (all-lt tr x) (<= x k))
           (equal (mput k v (append (to-list tr) c))
                  (append (to-list tr) (mput k v c))))
  :hints (("Goal" :use (:instance mput-append-after (a (to-list tr))))))

(defthm put-model
  (implies (and (natp k) (natp v) (treep tr) (bst tr))
           (equal (to-list (store-put k v tr)) (mput k v (to-list tr)))))

; ---------------------------------------------------------------------------
; del

(defthm mdel-absent
  (implies (and (true-listp a) (not (mget k a))) (equal (mdel k a) a)))

(defthm mdel-append
  (equal (mdel k (append a c))
         (if (mget k a) (append (mdel k a) c) (append a (mdel k c)))))

(defthm consp-tmin
  (implies (consp tr) (consp (tmin tr))))

(defthm to-list-del-min
  (implies (consp tr)
           (equal (cons (tmin tr) (to-list (del-min tr))) (to-list tr))))

(defthm del-model
  (implies (and (natp k) (treep tr) (bst tr))
           (equal (to-list (store-del k tr)) (mdel k (to-list tr)))))

; ---------------------------------------------------------------------------
; search trees are exactly the trees with sorted in-order lists

(defun sorted2 (m)
  (if (atom m) t (and (keys-gt (cdr m) (car (car m))) (sorted2 (cdr m)))))

(defthm sorted-keys-is-sorted2
  (equal (sorted-keys m) (sorted2 m)))

(defthm sorted2-append
  (equal (sorted2 (append a (cons e b)))
         (and (sorted2 a) (keys-lt a (car e)) (keys-gt b (car e)) (sorted2 b))))

(defthm bst-is-sorted
  (equal (bst tr) (sorted2 (to-list tr))))

(defthm to-list-sorted
  (implies (and (treep tr) (bst tr))
           (sorted-keys (to-list tr))))

(defthm entry-listp-append
  (implies (and (entry-listp a) (entry-listp b)) (entry-listp (append a b))))

(defthm entry-listp-to-list
  (implies (treep tr) (entry-listp (to-list tr))))

(defthm keys-gt-mput
  (implies (and (keys-gt m x) (< x k)) (keys-gt (mput k v m) x)))

(defthm keys-gt-mdel
  (implies (keys-gt m x) (keys-gt (mdel k m) x)))

(defthm sorted2-mput
  (implies (and (entry-listp m) (natp k) (sorted2 m)) (sorted2 (mput k v m))))

(defthm sorted2-mdel
  (implies (sorted2 m) (sorted2 (mdel k m))))

(defthm bst-put
  (implies (and (natp k) (natp v) (treep tr) (bst tr))
           (bst (store-put k v tr))))

(defthm bst-del
  (implies (and (natp k) (treep tr) (bst tr))
           (bst (store-del k tr))))

; ---------------------------------------------------------------------------
; from-list

(defthm to-list-snoc-tree
  (equal (to-list (snoc-tree k v tr))
         (append (to-list tr) (list (cons k v)))))

(defthm to-list-from-list-acc
  (implies (entry-listp m)
           (equal (to-list (from-list-acc m acc)) (append (to-list acc) m))))

(defthm from-list-entries
  (implies (entry-listp m)
           (equal (to-list (from-list m)) m)))

(defthm from-list-bst
  (implies (and (entry-listp m) (sorted-keys m))
           (bst (from-list m))))

; ---------------------------------------------------------------------------
; run

(defthm run-model-gen
  (implies (and (cmd-listp cs) (treep tr) (bst tr))
           (equal (run cs tr) (mrun cs (to-list tr)))))

(defthm run-model
  (implies (cmd-listp cs)
           (equal (run cs nil) (mrun cs nil))))

; ---------------------------------------------------------------------------
; balance

(defthm ht-mk
  (equal (ht (mk l k v r)) (+ 1 (max (ht l) (ht r))))
  :hints (("Goal" :in-theory (enable mk))))

(defthm avl-mk
  (equal (avl (mk l k v r))
         (and (<= (ht l) (+ (ht r) 1))
              (<= (ht r) (+ (ht l) 1))
              (avl l) (avl r)))
  :hints (("Goal" :in-theory (enable mk))))

(defthm avl-bal
  (implies (and (avl l) (avl r)
                (<= (ht l) (+ (ht r) 2))
                (<= (ht r) (+ (ht l) 2)))
           (avl (bal l k v r)))
  :hints (("Goal" :in-theory (enable bal))))

(defthm ht-bal-up-l
  (implies (and (avl l) (avl r)
                (<= (ht l) (+ (ht r) 2))
                (<= (ht r) (+ (ht l) 2))
                (<= (ht r) (ht l)))
           (<= (ht (bal l k v r)) (+ 1 (ht l))))
  :hints (("Goal" :in-theory (enable bal)))
  :rule-classes :linear)

(defthm ht-bal-up-r
  (implies (and (avl l) (avl r)
                (<= (ht l) (+ (ht r) 2))
                (<= (ht r) (+ (ht l) 2))
                (<= (ht l) (ht r)))
           (<= (ht (bal l k v r)) (+ 1 (ht r))))
  :hints (("Goal" :in-theory (enable bal)))
  :rule-classes :linear)

(defthm ht-bal-lo-l
  (implies (and (avl l) (avl r)
                (<= (ht l) (+ (ht r) 2))
                (<= (ht r) (+ (ht l) 2)))
           (<= (ht l) (ht (bal l k v r))))
  :hints (("Goal" :in-theory (enable bal)))
  :rule-classes :linear)

(defthm ht-bal-lo-r
  (implies (and (avl l) (avl r)
                (<= (ht l) (+ (ht r) 2))
                (<= (ht r) (+ (ht l) 2)))
           (<= (ht r) (ht (bal l k v r))))
  :hints (("Goal" :in-theory (enable bal)))
  :rule-classes :linear)

(defthm ht-bal-lo-l1
  (implies (and (avl l) (avl r)
                (<= (ht l) (+ (ht r) 2))
                (<= (ht r) (+ (ht l) 2))
                (<= (ht l) (+ (ht r) 1)))
           (<= (+ 1 (ht l)) (ht (bal l k v r))))
  :hints (("Goal" :in-theory (enable bal)))
  :rule-classes :linear)

(defthm ht-bal-lo-r1
  (implies (and (avl l) (avl r)
                (<= (ht l) (+ (ht r) 2))
                (<= (ht r) (+ (ht l) 2))
                (<= (ht r) (+ (ht l) 1)))
           (<= (+ 1 (ht r)) (ht (bal l k v r))))
  :hints (("Goal" :in-theory (enable bal)))
  :rule-classes :linear)

(defthm ht-bal-exact
  (implies (and (<= (ht l) (+ (ht r) 1))
                (<= (ht r) (+ (ht l) 1)))
           (equal (ht (bal l k v r)) (+ 1 (max (ht l) (ht r)))))
  :hints (("Goal" :in-theory (enable bal))))

(defthm avl-put-ht
  (implies (avl tr)
           (and (avl (store-put k v tr))
                (<= (ht tr) (ht (store-put k v tr)))
                (<= (ht (store-put k v tr)) (+ 1 (ht tr)))))
  :rule-classes nil)

(defthm avl-put
  (implies (and (natp k) (natp v) (treep tr) (avl tr))
           (avl (store-put k v tr)))
  :hints (("Goal" :use avl-put-ht)))

(defthm avl-del-min-ht
  (implies (avl tr)
           (and (avl (del-min tr))
                (<= (ht tr) (+ 1 (ht (del-min tr))))
                (<= (ht (del-min tr)) (ht tr))))
  :rule-classes nil)

(defthm avl-del-min
  (implies (avl tr) (avl (del-min tr)))
  :hints (("Goal" :use avl-del-min-ht)))

(defthm ht-del-min
  (implies (avl tr)
           (and (<= (ht tr) (+ 1 (ht (del-min tr))))
                (<= (ht (del-min tr)) (ht tr))))
  :hints (("Goal" :use avl-del-min-ht))
  :rule-classes :linear)

(defthm avl-bal-del-min
  (implies (and (avl l) (avl r) (consp r)
                (<= (ht l) (+ (ht r) 1))
                (<= (ht r) (+ (ht l) 1)))
           (avl (bal l (car (tmin r)) (cdr (tmin r)) (del-min r))))
  :hints (("Goal" :use ((:instance ht-del-min (tr r))))))

(defthm ht-bdm-lo-l
  (implies (and (avl l) (avl r) (consp r)
                (<= (ht l) (+ (ht r) 1))
                (<= (ht r) (+ (ht l) 1)))
           (<= (ht l) (ht (bal l (car (tmin r)) (cdr (tmin r)) (del-min r)))))
  :hints (("Goal" :use ((:instance ht-del-min (tr r)))))
  :rule-classes :linear)

(defthm ht-bdm-lo-r
  (implies (and (avl l) (avl r) (consp r)
                (<= (ht l) (+ (ht r) 1))
                (<= (ht r) (+ (ht l) 1)))
           (<= (ht r) (ht (bal l (car (tmin r)) (cdr (tmin r)) (del-min r)))))
  :hints (("Goal" :use ((:instance ht-del-min (tr r)))))
  :rule-classes :linear)

(defthm ht-bdm-up-l
  (implies (and (avl l) (avl r) (consp r)
                (<= (ht l) (+ (ht r) 1))
                (<= (ht r) (+ (ht l) 1))
                (<= (ht r) (ht l)))
           (<= (ht (bal l (car (tmin r)) (cdr (tmin r)) (del-min r))) (+ 1 (ht l))))
  :hints (("Goal" :use ((:instance ht-del-min (tr r)))))
  :rule-classes :linear)

(defthm ht-bdm-up-r
  (implies (and (avl l) (avl r) (consp r)
                (<= (ht l) (+ (ht r) 1))
                (<= (ht r) (+ (ht l) 1))
                (<= (ht l) (ht r)))
           (<= (ht (bal l (car (tmin r)) (cdr (tmin r)) (del-min r))) (+ 1 (ht r))))
  :hints (("Goal" :use ((:instance ht-del-min (tr r)))))
  :rule-classes :linear)

(defthm avl-del-ht
  (implies (avl tr)
           (and (avl (store-del k tr))
                (<= (ht tr) (+ 1 (ht (store-del k tr))))
                (<= (ht (store-del k tr)) (ht tr))))
  :rule-classes nil)

(defthm avl-del
  (implies (and (natp k) (treep tr) (avl tr))
           (avl (store-del k tr)))
  :hints (("Goal" :use avl-del-ht)))

(defthm avl-snoc-tree-ht
  (implies (avl tr)
           (and (avl (snoc-tree k v tr))
                (<= (ht tr) (ht (snoc-tree k v tr)))
                (<= (ht (snoc-tree k v tr)) (+ 1 (ht tr)))))
  :rule-classes nil)

(defthm avl-snoc-tree
  (implies (avl tr) (avl (snoc-tree k v tr)))
  :hints (("Goal" :use avl-snoc-tree-ht)))

(defthm avl-from-list-acc
  (implies (avl acc) (avl (from-list-acc m acc))))

(defthm from-list-avl
  (implies (entry-listp m)
           (avl (from-list m))))
