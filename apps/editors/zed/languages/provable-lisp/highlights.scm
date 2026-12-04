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

; ---- pythonic (docs/adr/0010-syntaxes.md). Its nodes are its own
; (identifier, call, definition), so nothing above matches them, but
; comments, numbers, strings and keywords are shared.

(hash_comment) @comment
(operator) @operator
(def_keyword) @keyword

["[" "]"] @punctuation.bracket
["," ":" "|" ":="] @punctuation.delimiter

; fun f, thm t, test t, prop p: the name is what it defines
(definition
  kind: (def_keyword) @_def
  name: (_) @function
  (#any-of? @_def "fun" "thm" "test" "prop"))

(definition
  kind: (def_keyword) @_def
  name: (_) @type
  (#any-of? @_def "type" "alias" "interface" "impl"))

(definition
  kind: (def_keyword) @_def
  name: (_) @constant
  (#eq? @_def "const"))

; Special forms, and the operators that are words.
((identifier) @keyword
  (#any-of? @keyword "match" "if" "elif" "else" "let" "fn" "mutual" "and" "or"))

(call
  function: (identifier) @keyword
  (#any-of? @keyword "implies" "not" "get" "change" "do" "use" "import" "in_theory" "declare" "axiom"))

; Any other call.
(call
  function: (identifier) @function.call
  (#not-any-of? @function.call
    "match" "if" "elif" "else" "let" "fn" "mutual" "and" "or"
    "implies" "not" "get" "change" "do" "use" "import" "in_theory" "declare" "axiom")
  (#not-match? @function.call "^[A-Z]"))

; Constants and types (types and type variables are capitalised).
((identifier) @constant.builtin
  (#any-of? @constant.builtin "nil" "t" "true" "false"))

((identifier) @type
  (#match? @type "^[A-Z]"))
