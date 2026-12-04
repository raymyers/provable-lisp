; The theorems to prove, as SPEC.provable's properties. PROOF.lisp must prove
; each under the same name with exactly this statement; check.sh confirms it.

(in-package "ACL2")

(defthm get-model
  (implies (and (natp k) (treep tr) (bst tr))
           (equal (store-get k tr) (mget k (to-list tr)))))

(defthm put-model
  (implies (and (natp k) (natp v) (treep tr) (bst tr))
           (equal (to-list (store-put k v tr)) (mput k v (to-list tr)))))

(defthm del-model
  (implies (and (natp k) (treep tr) (bst tr))
           (equal (to-list (store-del k tr)) (mdel k (to-list tr)))))

(defthm bst-put
  (implies (and (natp k) (natp v) (treep tr) (bst tr))
           (bst (store-put k v tr))))

(defthm bst-del
  (implies (and (natp k) (treep tr) (bst tr))
           (bst (store-del k tr))))

(defthm avl-put
  (implies (and (natp k) (natp v) (treep tr) (avl tr))
           (avl (store-put k v tr))))

(defthm avl-del
  (implies (and (natp k) (treep tr) (avl tr))
           (avl (store-del k tr))))

(defthm to-list-sorted
  (implies (and (treep tr) (bst tr))
           (sorted-keys (to-list tr))))

(defthm from-list-entries
  (implies (entry-listp m)
           (equal (to-list (from-list m)) m)))

(defthm from-list-bst
  (implies (and (entry-listp m) (sorted-keys m))
           (bst (from-list m))))

(defthm from-list-avl
  (implies (entry-listp m)
           (avl (from-list m))))

(defthm run-model
  (implies (cmd-listp cs)
           (equal (run cs nil) (mrun cs nil))))
