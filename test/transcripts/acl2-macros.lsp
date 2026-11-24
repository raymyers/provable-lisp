; logic: acl2
;
; defmacro, program-mode helper functions, defconst and progn.
; Macro bodies run in an untrusted evaluator (src/lisp.js); what they expand
; to is processed like any other input, so theorems are still proved and
; checked by mm0-c.

;; == The example of the ACL2 documentation (topic DEFMACRO)
(defmacro xor (x y)
  (list 'if x (list 'not y) y))
;=> ok
(xor t nil)
;=> T
(xor nil 5)
;=> 5
(defthm xor-commutes-propositionally
  (iff (xor a b) (xor b a)))
;=> ok

;; == Backquote, &optional, &rest, &key
(defmacro swap-args (f x y) `(,f ,y ,x))
;=> ok
(swap-args cons 1 2)
;=> (2 . 1)
(defmacro pair (x &optional (y 'nil)) `(cons ,x ,y))
;=> ok
(pair 1)
;=> (1)
(defmacro my-list (&rest args)
  (if (endp args)
      nil
    `(cons ,(car args) (my-list ,@(cdr args)))))
;=> ok
(my-list 1 2 3)
;=> (1 2 3)
(defmacro point (&key (x '0) (y '0)) `(cons ,x ,y))
;=> ok
(point :y 7)
;=> (0 . 7)
(point :z 1)
;=> error
(swap-args cons 1)
;=> error

;; == Macros in theorems and definitions
(defun app (x y)
  (if (consp x) (cons (car x) (app (cdr x) y)) y))
;=> ok
(defmacro app* (&rest xs)
  (if (endp (cdr xs)) (car xs) `(app ,(car xs) (app* ,@(cdr xs)))))
;=> ok
(app* '(1) '(2) '(3 4))
;=> (1 2 3 4)
(defthm app-assoc (equal (app (app x y) z) (app* x y z)))
;=> ok
(defun rev (x)
  (if (endp x) nil (app* (rev (cdr x)) (my-list (car x)))))
;=> ok
(rev '(1 2 3))
;=> (3 2 1)

;; == Generators: a program-mode helper builds names, a macro emits events
(defun suffix (sym str)
  (declare (xargs :mode :program))
  (intern-in-package-of-symbol
   (concatenate 'string (symbol-name sym) str)
   sym))
;=> ok
(defmacro defpair (name)
  (let ((pred (suffix name "-P"))
        (left (suffix name "->LEFT"))
        (right (suffix name "->RIGHT")))
    `(progn
       (defun ,name (l r) (cons l r))
       (defun ,pred (x) (consp x))
       (defun ,left (x) (car x))
       (defun ,right (x) (cdr x))
       (defthm ,(suffix left "-OF-CTOR") (equal (,left (,name l r)) l))
       (defthm ,(suffix right "-OF-CTOR") (equal (,right (,name l r)) r))
       (defthm ,(suffix pred "-OF-CTOR") (,pred (,name l r))))))
;=> ok
(defpair interval)
;=> ok
(interval->right (interval 1 5))
;=> 5
(defthm interval-p-is-consp (equal (interval-p x) (consp x)))
;=> ok

;; == defconst
(defconst *primaries* '(red green blue))
;=> ok
(len *primaries*)
;=> 3
(defmacro primary-count () (len *primaries*))
;=> ok
(primary-count)
;=> 3

;; == Program-mode functions are not in the logic
(defthm suffix-in-theorem (equal (suffix 'a "B") 'ab))
;=> error

;; == table and make-event
(table colors 'red 1)
;=> ok
(table colors 'green 2)
;=> ok
(make-event
 (let ((entries (table-alist 'colors (w state))))
   `(defconst *color-count* ,(len entries))))
;=> ok
*color-count*
;=> 2
; a generator that looks up a table: define a function returning each color's number
(defmacro def-color-fn (name)
  `(make-event
    (let ((entries (table-alist 'colors (w state))))
      (value (list 'defun ',name '(c)
                   (cons 'case (cons 'c (append (pairs-to-clauses entries) '((otherwise 0))))))))))
;=> ok
(defun pairs-to-clauses (entries)
  (declare (xargs :mode :program))
  (if (endp entries)
      nil
    (cons (list (car (car entries)) (cdr (car entries)))
          (pairs-to-clauses (cdr entries)))))
;=> ok
(def-color-fn color-number)
;=> ok
(color-number 'green)
;=> 2
(color-number 'blue)
;=> 0
