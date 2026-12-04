; Each top-level definition, and the members of a mutual group.

(source_file
  (list
    .
    (symbol) @context
    (#any-of? @context
      "defun" "defconstant" "defthm" "deftest" "deftype" "defalias" "definterface" "defimpl" "defprop"
      "defproof" "axiom" "declare" "import")
    .
    [
      (symbol) @name
      (list . (symbol) @name)
      (string) @name
    ]) @item)

(source_file
  (list
    .
    (symbol) @_mutual
    (#eq? @_mutual "mutual")
    (list
      .
      (symbol) @context
      .
      (symbol) @name) @item))

(comment) @annotation
(hash_comment) @annotation

; pythonic: each top-level form that defines something, and the members of
; a mutual group
(pythonic
  (form
    .
    (definition
      kind: (def_keyword) @context
      name: (_) @name)) @item)

(pythonic
  (form
    .
    (call
      function: (identifier) @context
      (#eq? @context "import")
      arguments: (parens . (string) @name)) @item))

(pythonic
  (form
    .
    (identifier) @_mutual
    (#eq? @_mutual "mutual")
    (definition
      kind: (def_keyword) @context
      name: (_) @name) @item))
