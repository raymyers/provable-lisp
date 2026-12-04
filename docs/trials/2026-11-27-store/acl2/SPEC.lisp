; A key-value store: an AVL tree, checked against a sorted list model.
; (The ACL2 statement of ../SPEC.provable.)
;
; The agent writes STORE-GET, STORE-PUT, STORE-DEL, TO-LIST and FROM-LIST
; (GET is a Common Lisp name, so the store's functions are prefixed). The
; spec says the tree agrees with the model (a list of entries sorted by
; key, each key once), stays a search tree and stays balanced, that a run of
; commands on the tree gives the model's answers, and that FROM-LIST builds
; a balanced tree from a sorted list. The theorems the agent must prove are
; in PROPS.lisp.

(in-package "ACL2")

; ---------------------------------------------------------------------------
; data

; an entry: (cons key val)
(defun entry (k v) (cons k v))
(defun entryp (e) (and (consp e) (natp (car e)) (natp (cdr e))))
(defun entry-listp (m)
  (if (consp m) (and (entryp (car m)) (entry-listp (cdr m))) (null m)))

; a tree: nil (tip) or (list 'bin h l k v r); h is the height the node stores
(defun bin (h l k v r) (list 'bin h l k v r))
(defun bin-h (x) (cadr x))
(defun bin-l (x) (caddr x))
(defun bin-k (x) (cadddr x))
(defun bin-v (x) (car (cddddr x)))
(defun bin-r (x) (cadr (cddddr x)))
(defun treep (x)
  (if (atom x)
      (null x)
    (and (equal (car x) 'bin)
         (true-listp x)
         (equal (len x) 6)
         (natp (bin-h x))
         (treep (bin-l x))
         (natp (bin-k x))
         (natp (bin-v x))
         (treep (bin-r x)))))

; an optional value: nil (none) or (list v) (some v)
(defun opt (v) (list v))

; ---------------------------------------------------------------------------
; the model: entries sorted by key, each key once

(defun mget (k m)
  (if (atom m)
      nil
    (if (equal k (car (car m)))
        (opt (cdr (car m)))
      (mget k (cdr m)))))

(defun mput (k v m)
  (if (atom m)
      (list (entry k v))
    (if (< k (car (car m)))
        (cons (entry k v) m)
      (if (equal k (car (car m)))
          (cons (entry k v) (cdr m))
        (cons (car m) (mput k v (cdr m)))))))

(defun mdel (k m)
  (if (atom m)
      nil
    (if (equal k (car (car m)))
        (cdr m)
      (cons (car m) (mdel k (cdr m))))))

; strictly increasing keys
(defun sorted-keys (m)
  (if (or (atom m) (atom (cdr m)))
      t
    (and (< (car (car m)) (car (cadr m)))
         (sorted-keys (cdr m)))))

; ---------------------------------------------------------------------------
; search trees and balance

(defun all-lt (x b)
  (if (atom x)
      t
    (and (< (bin-k x) b) (all-lt (bin-l x) b) (all-lt (bin-r x) b))))

(defun all-gt (x b)
  (if (atom x)
      t
    (and (> (bin-k x) b) (all-gt (bin-l x) b) (all-gt (bin-r x) b))))

(defun bst (x)
  (if (atom x)
      t
    (and (all-lt (bin-l x) (bin-k x))
         (all-gt (bin-r x) (bin-k x))
         (bst (bin-l x))
         (bst (bin-r x)))))

; the height, computed
(defun ht (x)
  (if (atom x)
      0
    (+ 1 (max (ht (bin-l x)) (ht (bin-r x))))))

; every stored height is right, and sibling heights differ by at most one
(defun avl (x)
  (if (atom x)
      t
    (and (equal (bin-h x) (ht x))
         (<= (ht (bin-l x)) (+ (ht (bin-r x)) 1))
         (<= (ht (bin-r x)) (+ (ht (bin-l x)) 1))
         (avl (bin-l x))
         (avl (bin-r x)))))

; ---------------------------------------------------------------------------
; commands: (list :put k v), (list :del k), (list :get k)

(defun cmdp (c)
  (and (true-listp c)
       (or (and (equal (car c) :put) (equal (len c) 3) (natp (cadr c)) (natp (caddr c)))
           (and (equal (car c) :del) (equal (len c) 2) (natp (cadr c)))
           (and (equal (car c) :get) (equal (len c) 2) (natp (cadr c))))))

(defun cmd-listp (cs)
  (if (consp cs) (and (cmdp (car cs)) (cmd-listp (cdr cs))) (null cs)))

(defun mrun (cs m)
  (if (atom cs)
      nil
    (let ((c (car cs)))
      (case (car c)
        (:put (mrun (cdr cs) (mput (cadr c) (caddr c) m)))
        (:del (mrun (cdr cs) (mdel (cadr c) m)))
        (otherwise (cons (mget (cadr c) m) (mrun (cdr cs) m)))))))
