; An adaptation of FTY ("fix your types"), books/centaur/fty in the ACL2
; community books, for nqthm-repl's ACL2 logic.
;
; The type generators below produce the definitions and theorems that FTY
; generates, with FTY's names, but they are written from scratch in the small
; Lisp of nqthm-repl (defmacro, program-mode helpers, make-event with table
; lookups). Differences from FTY:
;   * Recognizer shapes that FTY states with recursive helpers (ALISTP,
;     STRIP-CARS, NTH) are unrolled for the fixed list of fields; for a fixed
;     field list this is the same predicate.
;   * Only the core events are generated (no xdoc, no b* binders, no
;     deftypes mutual recursion, no :require/:reqfix).
;   * A DEFTAGSUM may be recursive (a field of its own type). Its count,
;     <name>-COUNT, is a macro for (ACL2-COUNT (<name>-FIX x)) rather than
;     FTY's sum over the recursive fields: integers are not closed under +
;     in this base theory, so a sum would not be provably natural. It
;     decreases on each recursive field all the same (<name>-COUNT-OF-...).
;   * In <name>-CASE with every kind covered, the last clause is the default.
;   * EQUAL-OF-<prod> (equality with a constructor call, decomposed into the
;     fields) is not generated yet: it needs reasoning about equalities of
;     conses that this prover does not do.
;   * Equivalence relations are defined, but there is no congruence-based
;     rewriting in this prover; the "deffixequiv" theorems are generated as
;     ordinary rewrite rules ((f (fix x)) = (f x)).

(in-package "FTY")

; std/util/cons: products that collapse (nil . nil) into nil (the :tree layout)
(defun prod-consp (x) (if (consp x) (and (or (car x) (cdr x)) t) (not x)))
(defun prod-cons (x y) (and (or x y) (cons x y)))

; ---------------------------------------------------------------------------
; The fixtype registry: key (type name or predicate) -> (name pred fix equiv)

(defun fty-getkw (k l default)
  (declare (xargs :mode :program))
  (cond ((atom l) default)
        ((and (eq (car l) k) (consp (cdr l))) (car (cdr l)))
        (t (fty-getkw k (cdr l) default))))

(defun fty-haskw (k l)
  (declare (xargs :mode :program))
  (cond ((atom l) nil)
        ((and (eq (car l) k) (consp (cdr l))) t)
        (t (fty-haskw k (cdr l)))))

(defun fty-cat (sym str)
  (declare (xargs :mode :program))
  (intern-in-package-of-symbol (concatenate 'string (symbol-name sym) str) sym))

(defun fty-cat3 (a str b)
  (declare (xargs :mode :program))
  (intern-in-package-of-symbol (concatenate 'string (symbol-name a) str (symbol-name b)) a))

(defun fty-kwd (sym)
  (declare (xargs :mode :program))
  (intern (symbol-name sym) "KEYWORD"))

(defun fty-lookup (type world)
  (declare (xargs :mode :program))
  (let ((e (assoc type (table-alist 'fty-fixtypes world))))
    (if e
        (cdr e)
      (er hard 'fty "This type is not known to FTY (use deffixtype)" type))))

(defmacro deffixtype (name &key pred fix equiv define (forward 'nil) (topic 'nil) (executablep 't))
  (let ((entry (list 'quote (list name pred fix equiv))))
    `(progn
       ,@(if define
             `((defun ,equiv (x y) (equal (,fix x) (,fix y))))
           nil)
       (table fty-fixtypes ',name ,entry)
       (table fty-fixtypes ',pred ,entry))))

; ---------------------------------------------------------------------------
; Product layouts

(defun fty-cdrs (n x)
  (declare (xargs :mode :program))
  (if (zp n) x (list 'cdr (fty-cdrs (- n 1) x))))

(defun fty-tree-acc (pos num expr)
  (declare (xargs :mode :program))
  (if (equal num 1)
      expr
    (let ((half (floor num 2)))
      (if (< pos half)
          (fty-tree-acc pos half (list 'car expr))
        (fty-tree-acc (- pos half) (- num half) (list 'cdr expr))))))

(defun fty-acc-body (layout pos num xb)
  (declare (xargs :mode :program))
  (case layout
    (:list (list 'car (fty-cdrs pos xb)))
    (:alist (list 'cdr (list 'car (fty-cdrs pos xb))))
    (otherwise (fty-tree-acc pos num xb))))

(defun fty-tree-ctor (names len cons)
  (declare (xargs :mode :program))
  (cond ((zp len) nil)
        ((equal len 1) (car names))
        (t (let ((half (floor len 2)))
             (list cons
                   (fty-tree-ctor (take half names) half cons)
                   (fty-tree-ctor (nthcdr half names) (- len half) cons))))))

(defun fty-alist-elts (names)
  (declare (xargs :mode :program))
  (if (endp names)
      nil
    (cons (list 'cons (list 'quote (car names)) (car names))
          (fty-alist-elts (cdr names)))))

(defun fty-ctor-body (layout names)
  (declare (xargs :mode :program))
  (case layout
    (:list (cons 'list names))
    (:alist (cons 'list (fty-alist-elts names)))
    (:tree (fty-tree-ctor names (len names) 'prod-cons))
    (otherwise (fty-tree-ctor names (len names) 'cons))))

(defun fty-list-shape (i n xb)
  (declare (xargs :mode :program))
  (if (>= i n)
      (list (list 'eq (fty-cdrs n xb) nil))
    (cons (list 'consp (fty-cdrs i xb)) (fty-list-shape (+ i 1) n xb))))

(defun fty-alist-shape (i names xb)
  (declare (xargs :mode :program))
  (if (endp names)
      (list (list 'eq (fty-cdrs i xb) nil))
    (let ((e (list 'car (fty-cdrs i xb))))
      (list* (list 'consp (fty-cdrs i xb))
             (list 'consp e)
             (list 'eq (list 'car e) (list 'quote (car names)))
             (fty-alist-shape (+ i 1) (cdr names) xb)))))

(defun fty-tree-shape (len expr consp)
  (declare (xargs :mode :program))
  (cond ((zp len) (list (list 'eq expr nil)))
        ((equal len 1) nil)
        (t (let ((half (floor len 2)))
             (cons (list consp expr)
                   (append (fty-tree-shape half (list 'car expr) consp)
                           (fty-tree-shape (- len half) (list 'cdr expr) consp)))))))

(defun fty-shape (layout names xb)
  (declare (xargs :mode :program))
  (case layout
    (:list (fty-list-shape 0 (len names) xb))
    (:alist (fty-alist-shape 0 names xb))
    (:tree (fty-tree-shape (len names) xb 'prod-consp))
    (otherwise (fty-tree-shape (len names) xb 'consp))))

; ---------------------------------------------------------------------------
; Fields: (name [type] [doc] [:default v] ...) or name

(defun fty-field-name (f)
  (declare (xargs :mode :program))
  (if (consp f) (car f) f))

(defun fty-field-type (f)
  (declare (xargs :mode :program))
  (if (and (consp f) (consp (cdr f)) (not (stringp (car (cdr f)))) (not (keywordp (car (cdr f)))))
      (let ((ty (car (cdr f)))) (if (consp ty) (car ty) ty))
    nil))

(defun fty-field-default (f)
  (declare (xargs :mode :program))
  (if (consp f) (fty-getkw :default (cdr f) nil) nil))

(defun fty-names (fields)
  (declare (xargs :mode :program))
  (if (endp fields) nil (cons (fty-field-name (car fields)) (fty-names (cdr fields)))))

; field info: (name pred fix acc acc-body default)
(defun fty-field-infos (fields pos num layout xb accprefix world self)
  (declare (xargs :mode :program))
  (if (endp fields)
      nil
    (let* ((f (car fields))
           (name (fty-field-name f))
           (type (fty-field-type f))
           ; self: the entry (name pred fix equiv) of a recursive type being defined
           (info (and type (if (and self (member-eq type (list (car self) (car (cdr self)))))
                               self
                             (fty-lookup type world)))))
      (cons (list name
                  (and info (car (cdr info)))
                  (and info (car (cdr (cdr info))))
                  (fty-cat3 accprefix "->" name)
                  (fty-acc-body layout pos num xb)
                  (fty-field-default f))
            (fty-field-infos (cdr fields) (+ pos 1) num layout xb accprefix world self)))))

(defun fi-name (i) (declare (xargs :mode :program)) (nth 0 i))
(defun fi-pred (i) (declare (xargs :mode :program)) (nth 1 i))
(defun fi-fix (i) (declare (xargs :mode :program)) (nth 2 i))
(defun fi-acc (i) (declare (xargs :mode :program)) (nth 3 i))
(defun fi-body (i) (declare (xargs :mode :program)) (nth 4 i))
(defun fi-default (i) (declare (xargs :mode :program)) (nth 5 i))

(defun fty-fixed (fix term)
  (declare (xargs :mode :program))
  (if fix (list fix term) term))

; (let ((f1 (fix1 body1)) ...) for the fix function; (f (fix f)) for the constructor
(defun fty-fix-bindings (infos use-body)
  (declare (xargs :mode :program))
  (if (endp infos)
      nil
    (let ((i (car infos)))
      (cons (list (fi-name i) (fty-fixed (fi-fix i) (if use-body (fi-body i) (fi-name i))))
            (fty-fix-bindings (cdr infos) use-body)))))

(defun fty-typechecks (infos)
  (declare (xargs :mode :program))
  (cond ((endp infos) nil)
        ((fi-pred (car infos))
         (cons (list (fi-pred (car infos)) (fi-body (car infos))) (fty-typechecks (cdr infos))))
        (t (fty-typechecks (cdr infos)))))

(defun fty-acc-calls (infos x)
  (declare (xargs :mode :program))
  (if (endp infos) nil (cons (list (fi-acc (car infos)) x) (fty-acc-calls (cdr infos) x))))

; ---------------------------------------------------------------------------
; Events for one product (shared by defprod and deftagsum)
;   guard: nil, or the kind test (equal (kind x) :k) for a product of a sum

(defun fty-accessor-defs (infos guard)
  (declare (xargs :mode :program))
  (if (endp infos)
      nil
    (let ((i (car infos)))
      (cons `(defun ,(fi-acc i) (x)
               ,(fty-fixed (fi-fix i)
                           (if guard
                               `(let ((x (and ,guard x))) ,(fi-body i))
                             (fi-body i))))
            (fty-accessor-defs (cdr infos) guard)))))

(defun fty-acc-of-ctor-thms (infos ctor names)
  (declare (xargs :mode :program))
  (if (endp infos)
      nil
    (let ((i (car infos)))
      (cons `(defthm ,(fty-cat3 (fi-acc i) "-OF-" ctor)
               (equal (,(fi-acc i) (,ctor ,@names))
                      ,(fty-fixed (fi-fix i) (fi-name i))))
            (fty-acc-of-ctor-thms (cdr infos) ctor names)))))

(defun fty-return-type-thms (infos)
  (declare (xargs :mode :program))
  (cond ((endp infos) nil)
        ((fi-pred (car infos))
         (let ((i (car infos)))
           (cons `(defthm ,(fty-cat3 (fi-pred i) "-OF-" (fi-acc i))
                    (,(fi-pred i) (,(fi-acc i) x)))
                 (fty-return-type-thms (cdr infos)))))
        (t (fty-return-type-thms (cdr infos)))))

(defun fty-acc-of-fix-thms (infos fix)
  (declare (xargs :mode :program))
  (if (endp infos)
      nil
    (let ((i (car infos)))
      (cons `(defthm ,(fty-cat (fty-cat3 (fi-acc i) "-OF-" fix) "-X")
               (equal (,(fi-acc i) (,fix x)) (,(fi-acc i) x)))
            (fty-acc-of-fix-thms (cdr infos) fix)))))

(defun fty-subst-nth (k new l)
  (declare (xargs :mode :program))
  (if (zp k) (cons new (cdr l)) (cons (car l) (fty-subst-nth (- k 1) new (cdr l)))))

; (ctor .. (fix f) ..) = (ctor .. f ..)
(defun fty-ctor-of-fix-thms (infos k ctor names)
  (declare (xargs :mode :program))
  (cond ((endp infos) nil)
        ((fi-fix (car infos))
         (let ((i (car infos)))
           (cons `(defthm ,(fty-cat3 (fty-cat3 ctor "-OF-" (fi-fix i)) "-" (fi-name i))
                    (equal (,ctor ,@(fty-subst-nth k (list (fi-fix i) (fi-name i)) names))
                           (,ctor ,@names)))
                 (fty-ctor-of-fix-thms (cdr infos) (+ k 1) ctor names))))
        (t (fty-ctor-of-fix-thms (cdr infos) (+ k 1) ctor names))))

(defun fty-equal-accs (infos x)
  (declare (xargs :mode :program))
  (if (endp infos)
      nil
    (let ((i (car infos)))
      (cons `(equal ,(fty-fixed (fi-fix i) (fi-name i)) (,(fi-acc i) ,x))
            (fty-equal-accs (cdr infos) x)))))

; make-foo / change-foo
(defun fty-maker-keys (infos)
  (declare (xargs :mode :program))
  (if (endp infos)
      nil
    (cons (list (fi-name (car infos)) (list 'quote (fi-default (car infos))))
          (fty-maker-keys (cdr infos)))))

(defun fty-change-args (names accs x args)
  (declare (xargs :mode :program))
  (if (endp names)
      nil
    (cons (if (fty-haskw (fty-kwd (car names)) args)
              (fty-getkw (fty-kwd (car names)) args nil)
            (list (car accs) x))
          (fty-change-args (cdr names) (cdr accs) x args))))

(defun fty-change-fn (ctor names accs x args)
  (declare (xargs :mode :program))
  (cons ctor (fty-change-args names accs x args)))

(defun fty-accs (infos)
  (declare (xargs :mode :program))
  (if (endp infos) nil (cons (fi-acc (car infos)) (fty-accs (cdr infos)))))

(defun fty-prod-macros (ctor infos)
  (declare (xargs :mode :program))
  (let ((names (fty-names-of infos)))
    (list `(defmacro ,(intern-in-package-of-symbol (concatenate 'string "MAKE-" (symbol-name ctor)) ctor)
               (&key ,@(fty-maker-keys infos))
             (list ',ctor ,@names))
          `(defmacro ,(intern-in-package-of-symbol (concatenate 'string "CHANGE-" (symbol-name ctor)) ctor)
               (x &rest args)
             (fty-change-fn ',ctor ',names ',(fty-accs infos) x args)))))

(defun fty-names-of (infos)
  (declare (xargs :mode :program))
  (if (endp infos) nil (cons (fi-name (car infos)) (fty-names-of (cdr infos)))))

; ---------------------------------------------------------------------------
; defprod

(defun defprod-events (name fields kwds world)
  (declare (xargs :mode :program))
  (let* ((pred (fty-getkw :pred kwds (fty-cat name "-P")))
         (fix (fty-getkw :fix kwds (fty-cat name "-FIX")))
         (equiv (fty-getkw :equiv kwds (fty-cat name "-EQUIV")))
         (tag (fty-getkw :tag kwds nil))
         (layout (fty-getkw :layout kwds :alist))
         (xb (if tag '(cdr x) 'x))
         (names (fty-names fields))
         (infos (fty-field-infos fields 0 (len fields) layout xb name world nil))
         (body1 (fty-ctor-body layout names))
         (ctor-body (if tag (list 'cons tag body1) body1))
         (shape (append (if tag (list '(consp x) (list 'eq '(car x) tag)) nil)
                        (fty-shape layout names xb))))
    `(progn
       (defun ,pred (x) (and ,@shape ,@(fty-typechecks infos)))
       (defun ,fix (x) (let ,(fty-fix-bindings infos t) ,ctor-body))
       (defun ,name ,names (let ,(fty-fix-bindings infos nil) ,ctor-body))
       ,@(fty-accessor-defs infos nil)
       (defthm ,(fty-cat3 pred "-OF-" name) (,pred (,name ,@names)))
       (defthm ,(fty-cat3 pred "-OF-" fix) (,pred (,fix x)))
       (defthm ,(fty-cat3 fix "-WHEN-" pred) (implies (,pred x) (equal (,fix x) x)))
       ,@(fty-acc-of-ctor-thms infos name names)
       ,@(fty-return-type-thms infos)
       ,@(fty-acc-of-fix-thms infos fix)
       ,@(fty-ctor-of-fix-thms infos 0 name names)
       (defthm ,(fty-cat name "-OF-FIELDS")
         (equal (,name ,@(fty-acc-calls infos 'x)) (,fix x)))
       (deffixtype ,name :pred ,pred :fix ,fix :equiv ,equiv :define t)
       ,@(fty-prod-macros name infos))))

(defun fty-split-kwds (args)
  ; the fields list, and the keyword options (which may come before or after it)
  (declare (xargs :mode :program))
  (cond ((atom args) (mv nil nil))
        ((keywordp (car args))
         (mv-let (fields kwds) (fty-split-kwds (cdr (cdr args)))
           (mv fields (list* (car args) (car (cdr args)) kwds))))
        ((stringp (car args)) (fty-split-kwds (cdr args)))
        (t (mv-let (fields kwds) (fty-split-kwds (cdr args))
             (declare (ignore fields))
             (mv (car args) kwds)))))

(defmacro defprod (name &rest args)
  `(make-event
    (mv-let (fields kwds) (fty-split-kwds ',args)
      (value (defprod-events ',name fields kwds (w state))))))

; ---------------------------------------------------------------------------
; deflist

(defun deflist-events (name kwds world)
  (declare (xargs :mode :program))
  (let* ((pred (fty-getkw :pred kwds (fty-cat name "-P")))
         (fix (fty-getkw :fix kwds (fty-cat name "-FIX")))
         (equiv (fty-getkw :equiv kwds (fty-cat name "-EQUIV")))
         (true-listp (fty-getkw :true-listp kwds nil))
         (elt (fty-lookup (fty-getkw :elt-type kwds nil) world))
         (ep (car (cdr elt)))
         (ef (car (cdr (cdr elt)))))
    `(progn
       (defun ,pred (x)
         (if (atom x) ,(if true-listp '(eq x nil) t) (and (,ep (car x)) (,pred (cdr x)))))
       (defun ,fix (x)
         (if (atom x) ,(if true-listp nil 'x) (cons (,ef (car x)) (,fix (cdr x)))))
       (defthm ,(fty-cat3 pred "-OF-" fix) (,pred (,fix x)))
       (defthm ,(fty-cat3 fix "-WHEN-" pred) (implies (,pred x) (equal (,fix x) x)))
       (defthm ,(fty-cat fix "-OF-CONS") (equal (,fix (cons a x)) (cons (,ef a) (,fix x))))
       (defthm ,(fty-cat pred "-OF-CONS") (equal (,pred (cons a x)) (and (,ep a) (,pred x))))
       (defthm ,(fty-cat3 pred "-OF-CDR-WHEN-" pred) (implies (,pred x) (,pred (cdr x))))
       (defthm ,(fty-cat (fty-cat3 ep "-OF-CAR-WHEN-" pred) "")
         (implies (and (,pred x) (consp x)) (,ep (car x))))
       (defthm ,(intern-in-package-of-symbol (concatenate 'string "LEN-OF-" (symbol-name fix)) fix)
         (equal (len (,fix x)) (len x)))
       (deffixtype ,name :pred ,pred :fix ,fix :equiv ,equiv :define t))))

(defmacro deflist (name &rest kwds)
  `(make-event (value (deflist-events ',name ',(fty-drop-strings kwds) (w state)))))

(defun fty-drop-strings (l)
  (declare (xargs :mode :program))
  (cond ((atom l) nil)
        ((stringp (car l)) (fty-drop-strings (cdr l)))
        (t (cons (car l) (fty-drop-strings (cdr l))))))

; ---------------------------------------------------------------------------
; deftagsum: products (:kind fields [doc] [:layout l]), default layout :list

(defun tagsum-prods (args)
  (declare (xargs :mode :program))
  (cond ((atom args) nil)
        ((and (consp (car args)) (keywordp (car (car args))))
         (cons (car args) (tagsum-prods (cdr args))))
        ((keywordp (car args)) (tagsum-prods (cdr (cdr args))))
        (t (tagsum-prods (cdr args)))))

(defun tagsum-kwds (args)
  (declare (xargs :mode :program))
  (cond ((atom args) nil)
        ((keywordp (car args)) (list* (car args) (car (cdr args)) (tagsum-kwds (cdr (cdr args)))))
        (t (tagsum-kwds (cdr args)))))

(defun tagsum-prod-fields (p)
  (declare (xargs :mode :program))
  (let ((rest (cdr p)))
    (if (and (consp rest) (listp (car rest))) (car rest) nil)))

(defun tagsum-kind-cond (kinds)
  (declare (xargs :mode :program))
  (if (endp (cdr kinds))
      (list (list 't (car kinds)))
    (cons (list (list 'eq '(car x) (car kinds)) (car kinds))
          (tagsum-kind-cond (cdr kinds)))))

(defun tagsum-kinds (prods)
  (declare (xargs :mode :program))
  (if (endp prods) nil (cons (car (car prods)) (tagsum-kinds (cdr prods)))))

; per product: (kind ctor infos names layout)
(defun tagsum-prod-infos (name prods world self)
  (declare (xargs :mode :program))
  (if (endp prods)
      nil
    (let* ((p (car prods))
           (kind (car p))
           (fields (tagsum-prod-fields p))
           (layout (fty-getkw :layout (cdr (cdr p)) :list))
           (ctor (fty-cat3 name "-" (intern (symbol-name kind) "ACL2")))
           (infos (fty-field-infos fields 0 (len fields) layout '(cdr x) ctor world self)))
      (cons (list kind ctor infos (fty-names fields) layout)
            (tagsum-prod-infos name (cdr prods) world self)))))

(defun tagsum-pred-clauses (pinfos)
  (declare (xargs :mode :program))
  (if (endp pinfos)
      nil
    (let* ((p (car pinfos))
           (kind (nth 0 p)) (infos (nth 2 p)) (names (nth 3 p)) (layout (nth 4 p))
           (check (cons 'and (append (fty-shape layout names '(cdr x)) (fty-typechecks infos)))))
      (cons (if (endp (cdr pinfos))
                (list 't (list 'and (list 'eq '(car x) kind) check))
              (list (list 'eq '(car x) kind) check))
            (tagsum-pred-clauses (cdr pinfos))))))

(defun tagsum-fix-clauses (pinfos)
  (declare (xargs :mode :program))
  (if (endp pinfos)
      nil
    (let* ((p (car pinfos))
           (kind (nth 0 p)) (infos (nth 2 p)) (names (nth 3 p)) (layout (nth 4 p)))
      ; the last product is the default, as the kind function makes it
      (cons (list (if (endp (cdr pinfos)) 'otherwise kind)
                  (list 'let (fty-fix-bindings infos t)
                        (list 'cons kind (fty-ctor-body layout names))))
            (tagsum-fix-clauses (cdr pinfos))))))

(defun tagsum-prod-events (pinfos pred fix kindfn)
  (declare (xargs :mode :program))
  (if (endp pinfos)
      nil
    (let* ((p (car pinfos))
           (kind (nth 0 p)) (ctor (nth 1 p)) (infos (nth 2 p)) (names (nth 3 p)) (layout (nth 4 p))
           (guard (list 'equal (list kindfn 'x) kind)))
      (append
       `((defun ,ctor ,names (let ,(fty-fix-bindings infos nil) (cons ,kind ,(fty-ctor-body layout names))))
         ,@(fty-accessor-defs infos guard)
         (defthm ,(fty-cat3 kindfn "-OF-" ctor) (equal (,kindfn (,ctor ,@names)) ,kind))
         (defthm ,(fty-cat3 pred "-OF-" ctor) (,pred (,ctor ,@names)))
         ,@(fty-acc-of-ctor-thms infos ctor names)
         ,@(fty-return-type-thms infos)
         ,@(fty-acc-of-fix-thms infos fix)
         ,@(fty-ctor-of-fix-thms infos 0 ctor names)
         ,@(fty-prod-macros ctor infos))
       (tagsum-prod-events (cdr pinfos) pred fix kindfn)))))

; Recursive sums: a field whose type is the sum itself. The kind of an atom
; is the first product without recursive fields (the base case), the fix
; recurses on the raw fields of a cons, and a count function (FTY's
; <name>-COUNT) gives the measure for functions that recurse on accessors.

(defun tagsum-rec-infos (infos fix)
  (declare (xargs :mode :program))
  (cond ((endp infos) nil)
        ((eq (fi-fix (car infos)) fix) (cons (car infos) (tagsum-rec-infos (cdr infos) fix)))
        (t (tagsum-rec-infos (cdr infos) fix))))

(defun tagsum-recursivep (pinfos fix)
  (declare (xargs :mode :program))
  (cond ((endp pinfos) nil)
        ((tagsum-rec-infos (nth 2 (car pinfos)) fix) t)
        (t (tagsum-recursivep (cdr pinfos) fix))))

(defun tagsum-base (pinfos fix)
  (declare (xargs :mode :program))
  (cond ((endp pinfos) (er hard 'deftagsum "A recursive sum needs a product without recursive fields"))
        ((tagsum-rec-infos (nth 2 (car pinfos)) fix) (tagsum-base (cdr pinfos) fix))
        (t (car pinfos))))

(defun tagsum-count-thms (pinfos fix count kindfn)
  (declare (xargs :mode :program))
  (if (endp pinfos)
      nil
    (append (tagsum-count-acc-thms (tagsum-rec-infos (nth 2 (car pinfos)) fix) (nth 0 (car pinfos)) count kindfn)
            (tagsum-count-thms (cdr pinfos) fix count kindfn))))

(defun tagsum-count-acc-thms (infos kind count kindfn)
  (declare (xargs :mode :program))
  (if (endp infos)
      nil
    (cons `(defthm ,(fty-cat3 count "-OF-" (fi-acc (car infos)))
             (implies (equal (,kindfn x) ,kind)
                      (< (,count (,(fi-acc (car infos)) x)) (,count x))))
          (tagsum-count-acc-thms (cdr infos) kind count kindfn))))

(defun deftagsum-events (name args world)
  (declare (xargs :mode :program))
  (let* ((kwds (tagsum-kwds args))
         (prods (tagsum-prods args))
         (pred (fty-getkw :pred kwds (fty-cat name "-P")))
         (fix (fty-getkw :fix kwds (fty-cat name "-FIX")))
         (equiv (fty-getkw :equiv kwds (fty-cat name "-EQUIV")))
         (kindfn (fty-getkw :kind kwds (fty-cat name "-KIND")))
         (casem (fty-getkw :case kwds (fty-cat name "-CASE")))
         (count (fty-getkw :count kwds (fty-cat name "-COUNT")))
         (kinds (tagsum-kinds prods))
         (pinfos (tagsum-prod-infos name prods world (list name pred fix equiv)))
         (recp (tagsum-recursivep pinfos fix))
         (base (and recp (tagsum-base pinfos fix)))
         (fix-clauses (tagsum-fix-clauses pinfos)))
    `(progn
       (defun ,kindfn (x)
         (cond ,@(if recp (list (list '(atom x) (car base))) nil)
               ,@(tagsum-kind-cond kinds)))
       (defun ,pred (x)
         (and (consp x) (cond ,@(tagsum-pred-clauses pinfos))))
       (defun ,fix (x)
         ,(if recp
              `(if (consp x) (case (,kindfn x) ,@fix-clauses) ,(car (cdr (assoc (if (eq (car base) (car (car (last pinfos)))) 'otherwise (car base)) fix-clauses))))
            `(case (,kindfn x) ,@fix-clauses)))
       (defthm ,(fty-cat3 pred "-OF-" fix) (,pred (,fix x)))
       (defthm ,(fty-cat3 fix "-WHEN-" pred) (implies (,pred x) (equal (,fix x) x)))
       (defthm ,(fty-cat (fty-cat3 kindfn "-OF-" fix) "-X") (equal (,kindfn (,fix x)) (,kindfn x)))
       (defthm ,(fty-cat kindfn "-POSSIBILITIES")
         (or ,@(fty-kind-eqs kindfn kinds))
         :rule-classes nil)
       ,@(tagsum-prod-events pinfos pred fix kindfn)
       ,@(if recp
             ; FTY's count is a function summing over the recursive fields. In
             ; this base theory integers are not closed under +, so that would
             ; not be provably natural; this count is (a macro for) ACL2-COUNT
             ; of the fixed object, a natural number that decreases on each
             ; recursive field all the same
             `((defmacro ,count (x) (list 'acl2-count (list ',fix x)))
               (defthm ,(fty-cat3 count "-OF-" fix) (equal (,count (,fix x)) (,count x)))
               ,@(tagsum-count-thms pinfos fix count kindfn))
           nil)
       (deffixtype ,name :pred ,pred :fix ,fix :equiv ,equiv :define t)
       (defmacro ,casem (x &rest cases)
         (cons 'case (cons (list ',kindfn x) (fty-case-complete (fty-case-clauses cases) ',kinds)))))))

(defun fty-kind-eqs (kindfn kinds)
  (declare (xargs :mode :program))
  (if (endp kinds) nil (cons (list 'equal (list kindfn 'x) (car kinds)) (fty-kind-eqs kindfn (cdr kinds)))))

; (foo-case x :k1 e1 :k2 e2) or (foo-case x (:k1 e1) (:k2 e2))
(defun fty-case-clauses (cases)
  (declare (xargs :mode :program))
  (cond ((atom cases) nil)
        ((keywordp (car cases)) (cons (list (car cases) (car (cdr cases))) (fty-case-clauses (cdr (cdr cases)))))
        (t (cons (car cases) (fty-case-clauses (cdr cases))))))

; when the clauses cover every kind, the last one is the default (as the kind
; function never returns anything else)
(defun fty-case-covers (clauses kinds)
  (declare (xargs :mode :program))
  (cond ((endp kinds) t)
        ((assoc (car kinds) clauses) (fty-case-covers clauses (cdr kinds)))
        (t nil)))

(defun fty-case-complete (clauses kinds)
  (declare (xargs :mode :program))
  (if (and (consp clauses) (fty-case-covers clauses kinds))
      (append (butlast clauses 1) (list (cons 'otherwise (cdr (car (last clauses))))))
    clauses))

(defmacro deftagsum (name &rest args)
  `(make-event (value (deftagsum-events ',name ',args (w state)))))
