; logic: acl2
;
; FTY ("fix your types") examples, using the adaptation in books/centaur/fty.
; The first part is books/centaur/fty/tests/simple.lisp from the ACL2
; community books (commit 654699634dbb820f26dc25a18e39484b9c295672); the
; rest uses the generated functions and theorems.

;; == tests/simple.lisp
(in-package "FTY")
;=> ok
(include-book "../deftypes")
;=> error   ; adapted: relative book names are not supported; we include the books by their system names below
(include-book "centaur/fty/deftypes" :dir :system)
;=> ok
(include-book "centaur/fty/basetypes" :dir :system)
;=> ok
(defprod student
  :tag :student
  ((name stringp)
   (age natp)))
;=> ok
(defprod teacher
  :tag :teacher
  ((name stringp)
   (grade natp)))
;=> ok
(deftranssum person
  (student
   teacher-p))
;=> ok   ; xfail: deftranssum is not adapted yet
(deftagsum candy
  (:chocolate
   ((darkness integerp)
    (maker stringp)))
  (:hard
   ((has-sugarp booleanp)
    (style stringp))))
;=> ok
(defprod constest
  :layout :tree
  ((foo stringp)
   (bar acl2::maybe-natp)))
;=> ok

;; == Using the generated functions
(student "Ada" 36)
;=> (:STUDENT (NAME . "Ada") (AGE . 36))
(student->age (student "Ada" -5))
;=> 0
(student-p (student "Ada" 36))
;=> T
(student-p '(:student (name . "Ada") (age . "old")))
;=> NIL
(student-fix 7)
;=> (:STUDENT (NAME . "") (AGE . 0))
(make-student :name "Bob")
;=> (:STUDENT (NAME . "Bob") (AGE . 0))
(change-student (student "Ada" 36) :age 37)
;=> (:STUDENT (NAME . "Ada") (AGE . 37))
(candy-chocolate 70 "Lindt")
;=> (:CHOCOLATE 70 "Lindt")
(candy-kind (candy-hard t "mint"))
;=> :HARD
(candy-chocolate->darkness (candy-hard t "mint"))
;=> 0
(candy-case (candy-hard t "mint") :chocolate 'brown :hard 'clear)
;=> CLEAR
(constest "x" 3)
;=> ("x" . 3)
(constest-p (constest "" nil))
;=> T

;; == Theorems about the generated types
(defun older (s)
  (student (student->name s) (+ 1 (student->age s))))
;=> ok
(defthm student-p-of-older (student-p (older s)))
;=> ok
(defthm name-of-older (equal (student->name (older s)) (student->name s)))
;=> ok
(defun chocolatep (c) (equal (candy-kind c) :chocolate))
;=> ok
(defthm chocolatep-of-candy-chocolate (chocolatep (candy-chocolate d m)))
;=> ok

;; == deflist
(deflist student-list :elt-type student :true-listp t)
;=> ok
(student-list-p (list (student "Ada" 36) (student "Bob" 20)))
;=> T
(student-list-fix (list 5))
;=> ((:STUDENT (NAME . "") (AGE . 0)))
(defun names (l)
  (if (atom l) nil (cons (student->name (car l)) (names (cdr l)))))
;=> ok
(defthm len-of-names (equal (len (names l)) (len l)))
;=> ok
