; Provable Lisp. The patterns are written not to overlap: a symbol gets at
; most one capture.

(comment) @comment
(lang_line) @preproc
(number) @number
(string) @string
(escape_sequence) @string.escape
(keyword) @string.special.symbol

["(" ")"] @punctuation.bracket

; Definition forms: the head is a keyword, the name is what it defines.
(list
  .
  (symbol) @keyword
  (#any-of? @keyword
    "defun" "defconstant" "defthm" "deftest" "deftype" "defalias" "definterface" "defimpl" "defprop"
    "defproof" "axiom" "declare" "mutual" "import" "in-theory"))

; (defconstant limit ..): the name is a constant
(list
  .
  (symbol) @_def
  (#eq? @_def "defconstant")
  .
  (symbol) @constant)

(list
  .
  (symbol) @_def
  (#any-of? @_def "defun" "defthm" "deftest" "defprop" "defproof" "axiom" "declare")
  .
  (symbol) @function)

; (deftype Flag ..), (deftype (Bind E) ..), (defalias (Map K V) ..)
(list
  .
  (symbol) @_def
  (#any-of? @_def "deftype" "defalias" "definterface" "defimpl")
  .
  [
    (symbol) @type
    (list . (symbol) @type)
  ])

; Special forms.
(list
  .
  (symbol) @keyword
  (#any-of? @keyword "match" "get" "change" "if" "let" "fn" "do" "implies" "and" "or" "not" "use"))

; Built-in operators in head position.
(list
  .
  (symbol) @operator
  (#any-of? @operator "=" "+" "-" "*" "/" "<" "<=" ">" ">=" "/="))

; Any other head is a call.
(list
  .
  (symbol) @function.call
  (#not-any-of? @function.call
    "defun" "defconstant" "defthm" "deftest" "deftype" "defalias" "definterface" "defimpl" "defprop"
    "defproof" "axiom" "declare" "mutual" "import" "in-theory"
    "match" "get" "change" "if" "let" "fn" "do" "implies" "and" "or" "not" "use"
    "=" "+" "-" "*" "/" "<" "<=" ">" ">=" "/="
    "nil" "t" "true" "false")
  (#not-match? @function.call "^[A-Z]"))

; Constants and types (types and type variables are capitalised).
((symbol) @constant.builtin
  (#any-of? @constant.builtin "nil" "t" "true" "false"))

((symbol) @type
  (#match? @type "^[A-Z]"))
