// `canon explain CODE` pages and `canon guide TOPIC` subguides.

export const CODES = {
  E000: ['Not implemented', 'The command or feature is not implemented yet.', null, null],
  E001: ['Syntax', 'A form does not have the expected shape.', '(defun f ((x Nat)) Nat)', 'Give every defun a body: (defun f ((x Nat)) Nat x).'],
  E002: ['Unknown name', 'A name is not a parameter, constructor, def, impl or type in scope.', '(defun f ((x Nat)) Nat (g x))', 'Define g first, or import the file that defines it.'],
  E003: ['Type mismatch', 'A term does not have the type its position needs.', '(defun f ((x Nat)) Bool (+ x 1))', 'Return a Bool, or change the declared return type.'],
  E004: ['Match not exhaustive', 'Some value of the scrutinee matches no case. The error shows one with :missing.', '(match xs ((cons h _) h))', 'Add the missing case: (nil 0), or end with a (_ ...) case.'],
  E005: ['Empty type', 'Every constructor needs a value of the type itself to build, so the type has no values.', '(deftype Void (loop (v Void)))', 'Add a constructor that does not need the type: (deftype T done (loop (v T))).'],
  E006: ['Used before definition', 'Definitions come before use, and there is no mutual recursion.', '(defun f ((x Nat)) Nat (g x))\n(defun g ((x Nat)) Nat x)', 'Move g above f. For two functions that call each other, write one def with an argument that selects the part, and a size measure.'],
  E007: ['Parameter needs a type', 'Every parameter is written (name Type).', '(defun f (x) Nat x)', '(defun f ((x Nat)) Nat x)'],
  E008: ['Template recursion', 'A recursive call passes a new function for a function parameter, so compiling it would create a new function at every level.', '(defun g ((f (-> Nat Nat)) (xs (List Nat))) (List Nat)\n  (match xs (nil nil) ((cons h t) (cons (f h) (g (fn (x) (f (f x))) t)))))', 'Pass the parameter itself (g f t), or a function that does not mention f.'],
  E009: ['Nested recursion', 'An argument of a recursive call calls the def itself, so its measure obligation would mention the def.', '(defun g ((n Nat)) Nat :measure n (if (= n 0) 0 (g (g (- n 1)))))', 'Compute the inner call first in a separate def, and prove the bound you need about it.'],
  E010: ['Signature differs', 'A def must have exactly the signature its declare (or interface) gives.', '(declare double ((x Nat)) Nat)\n(defun double ((x Int)) Int (+ x x))', 'Use the declared parameter names and types.'],
  E011: ['Already defined', 'A name is defined twice, or code redefines a type from the spec.', '(deftype Color red green)  ; in SPEC.canon\n(deftype Color red green blue)  ; in code', 'Use the spec\'s type, and add private types under new names.'],
  E012: ['IO outside IO', 'IO defs are outside the logic: properties and pure defs cannot call them.', '(defprop p () (= (main) (main)))', 'Put the logic in a pure def and state properties of that.'],
  E013: ['Circular citation', 'Proofs cite each other in a cycle, so none of them is proven. The cycle is printed.', '(defproof p (use (q x)))\n(defproof q (use (p x)))', 'Prove one of them without the other.'],
  E014: ['No axioms', 'There are no axioms outside Base.', '(defaxiom a ((x Nat)) (= x 0))', 'State a defprop and prove it.'],
  E015: ['Import cycle', 'Files import each other in a cycle.', null, 'Move the shared definitions to a file both import.'],
  E016: ['Not implemented', 'A form that the guide describes is not implemented yet.', null, null],
  E017: ['No definition', 'A declared function has no definition yet, so it cannot run.', '(declare isort ((O (Order T)) (xs (List T))) (List T))', 'Define it in a code file that imports the spec.'],
  E018: ['Out of steps', 'Evaluation ran too long.', null, 'Evaluate on smaller inputs.'],
  E019: ['Cannot test', 'Values of a type cannot be generated for testing.', null, null],
  E020: ['Bad proof step', 'A proof step is malformed or cannot apply here.', '(defproof p (induct (ih xs)))', 'See the table of steps in the guide: use, induct, cases, case, have, auto, ?, todo.'],
  E021: ['Stuck', 'auto could not close a goal. The report lists :blocked calls (with what they wait on), :near-misses (rules whose condition failed), a :counterexample search, and :suggest (fixes tested but not proven).',
    '(defproof sorted-insert (induct (insert O x xs)))', 'Read :suggest first, then :near-misses, then :blocked. A (cases t) on a blocking variable, or a lemma about the stuck term, is the usual next step.'],
  E022: ['Bad ih citation', 'ih is cited at arguments that are not smaller than the case\'s, so it is not an induction hypothesis.', '(induct xs (case (cons h t) (use (ih (cons h xs)))))', 'Cite ih at a strict subterm of the induction variable, such as (ih t).'],
  E030: ['Open measure obligation', 'A recursive call\'s :measure decrease was not proven by auto, so the def is not admitted. It still runs, but proofs that need its equation are blocked.',
    '(defun range ((lo Nat) (hi Nat)) (List Nat)\n  :measure (* (- hi lo) (- hi lo))\n  (if (>= lo hi) nil (cons lo (range (+ lo 1) hi))))',
    'Use a simpler :measure such as (- hi lo), or prove the obligation: (defproof range.measure.1 ...).'],
  A003: ['Mutation survivor', 'A small change to the code still meets the whole spec, so the spec is missing a property.', null, 'Report the survivor to whoever writes the spec, with a property that the mutant fails.'],
};

export function explain(code) {
  const c = CODES[code];
  if (!c) return null;
  const [title, what, example, fix] = c;
  let s = `${code}: ${title}\n\n${what}\n`;
  if (example) s += `\nExample:\n\n${example.split('\n').map((l) => `    ${l}`).join('\n')}\n`;
  if (fix) s += `\nFix: ${fix}\n`;
  return s;
}

export const GUIDES = {
  io: `IO

Defs returning (IO T) are outside the logic: they may loop, and no property
can mention them. (print x) prints a value. Keep IO thin: put the logic in a
pure function the spec covers, such as (step state input).

Foreign code is declared with extern, and must return IO:

    (extern read-line () (IO String))

Not implemented yet: do blocks, files, sockets, processes, concurrency.
`,
  arrays: `Arrays

Single-owner arrays with in-place writes, and properties relating each
array operation to the same operation on lists. Not implemented yet.
`,
  par: `Parallel calls

(par a b) evaluates a and b in parallel; the logic sees the result as a
pair. Not implemented yet.
`,
  ints: `Fixed-width integers

U8, U32 and U64 wrap around; conversions to and from Nat and Int are
explicit. Not implemented yet.
`,
  base: `Base

Types: Nat, Int, Bool, String, Unit (unit), (List A) (nil, cons),
(Maybe A) (none, some), (IO A).

    (len ((xs (List A)))) Nat
    (append ((xs (List A)) (ys (List A)))) (List A)
    (all ((p (-> A Bool)) (xs (List A)))) Bool
    (nth ((xs (List A)) (i Nat))) (Maybe A)
    (size x) Nat, for every type
    (?? m d), the value in (some x), or d

    (definterface (Order T)
      (le ((a T) (b T)) Bool)
      (defprop total ((a T) (b T)) (or (le a b) (le b a)))
      (defprop trans ((a T) (b T) (c T)) (implies (and (le a b) (le b c)) (le a c))))
    (defimpl NatOrder (Order Nat) (le ((a Nat) (b Nat)) Bool (<= a b)))
`,
};
