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
