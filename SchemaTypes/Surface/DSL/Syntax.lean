import Lean

/-!
# Concrete syntax of the surface language

The grammar follows `Parser.fsy` of the F# implementation (and Table 2 of
`doc/surface-and-core.tex`). Differences:

* comments are written `--` (Lean comments) instead of `//`;
* kinds may be parenthesized, so that higher-order kinds such as `(* -> *) -> *` can be written;
* a kind may have an anonymous index parameter, `q -> κ`, mirroring the anonymous abstraction
  `q => τ` of types. The pretty printer uses this form for proof parameters, `prf φ -> κ`;
* a predicate signature may have an empty string section and a nonempty proof section;
* a predicate signature may end with functional dependencies among its formals,
  `where x₁, …, xₘ -> y₁, …, yₖ; …`, which the F# implementation does not have;
* a dictionary may be written `{ [x₁ : c₁, …, xₙ : cₙ] in φ₁, …, φₖ : τ }`, a *subset*
  dictionary, whose keys are some of the strings that satisfy the guards. The F# implementation
  expresses this with a nested `predicates` block instead;
* a `predicates` block may only begin a schema (category `st_schema`), where it declares the
  predicates that the schema is parameterized by. It is not a type;
* string sorts include the sorts of the SchemaTypes2 implementation: character-delimited tuples
  `tuple '|' { a : c₁, b : c₂ }`, prefix-discriminated unions `(c₁ | c₂)`, and `(c without 'd')`.
  A schema may begin with sort definitions `sort X = c`, which name a string sort for the rest of
  the schema. The elaborator expands each name to its definition; the abstract syntax has no
  sort names.

All syntax categories use `behavior := symbol`, so the keywords of the surface language (`str`,
`pred`, `prf`, `true`, `predicates`, `type`) are not reserved words in ordinary Lean code.
-/

namespace SchemaTypes.Surface.DSL

/-- String sorts: `str` or a string literal. -/
declare_syntax_cat st_strsort (behavior := symbol)
/-- Atoms: an index variable or a string literal. -/
declare_syntax_cat st_atom (behavior := symbol)
/-- Predicate applications `P(e₁, …, eₙ)`. -/
declare_syntax_cat st_predapp (behavior := symbol)
/-- Formulas: `true` or a predicate application. -/
declare_syntax_cat st_formula (behavior := symbol)
/-- String formals of a predicate signature, `x : c`. -/
declare_syntax_cat st_formal (behavior := symbol)
/-- Functional dependencies `x₁, …, xₘ -> y₁, …, yₖ` among the formals of a signature. -/
declare_syntax_cat st_fundep (behavior := symbol)
/-- Predicate signatures `(a₁ : c₁, …, aₙ : cₙ | α₁, …, αₘ) where X₁ -> Y₁; …; Xₖ -> Yₖ`. -/
declare_syntax_cat st_sig (behavior := symbol)
/-- Sorts: string sorts, `prf φ`, `pred S`. -/
declare_syntax_cat st_sort (behavior := symbol)
/-- Kinds. -/
declare_syntax_cat st_kind (behavior := symbol)
/-- Keys of a dictionary, `x : c` or `x`. -/
declare_syntax_cat st_key (behavior := symbol)
/-- Fields of a record, `ℓ : τ`. -/
declare_syntax_cat st_field (behavior := symbol)
/-- Predicate definitions in a `predicates` block, `P S`. -/
declare_syntax_cat st_preddef (behavior := symbol)
/-- Type definitions, `type X = τ`. -/
declare_syntax_cat st_typedef (behavior := symbol)
/-- Arguments of an application: an atom `e` or a type `!σ`. -/
declare_syntax_cat st_arg (behavior := symbol)
/-- Types. -/
declare_syntax_cat st_ty (behavior := symbol)
/-- Fields of a tuple sort, `x : c` or `x : c : 'δ'`. -/
declare_syntax_cat st_tfield (behavior := symbol)
/-- The excluded characters of a `without` sort, `without 'd₁', …, 'dₖ'`. A category of its own,
so that `without` is the first atom of a production and not a reserved word of Lean. -/
declare_syntax_cat st_without (behavior := symbol)
/-- Sort definitions, `sort X = c`. -/
declare_syntax_cat st_sortdef (behavior := symbol)
/-- A `predicates` block, `predicates P₁ S₁ … Pₙ Sₙ end`. A category of its own, so that
`predicates` is the first atom of a production even when sort definitions precede the block. -/
declare_syntax_cat st_predblock (behavior := symbol)
/-- Schemas: sort definitions, an optional `predicates` block, then a type. -/
declare_syntax_cat st_schema (behavior := symbol)

syntax "str" : st_strsort
/-- The nonempty strings, `str+`. Not in the specification. -/
syntax "str" noWs "+" : st_strsort
syntax str : st_strsort
/-- A string sort defined by `sort X = c` earlier in the schema. -/
syntax ident : st_strsort
/-- A character-delimited tuple, `tuple 'δ' { x₁ : c₁, …, xₙ : cₙ }` with the delimiter `δ` between
every two fields, or `tuple { x₁ : c₁ : 'δ₁', …, xₙ : cₙ }` with a delimiter after each field but the
last. -/
syntax "tuple " (char)? "{" st_tfield,+ "}" : st_strsort
/-- A prefix-discriminated union `(c₁ | … | cₙ)` of two or more sorts. -/
syntax "(" st_strsort " | " sepBy1(st_strsort, " | ") ")" : st_strsort
/-- A prefix-discriminated union written with a leading bar, `(| c₁ | … | cₙ)`, which may have a
single alternative. -/
syntax "(" " | " sepBy1(st_strsort, " | ") ")" : st_strsort
/-- The strings of sort `c` that contain none of the characters `d₁, …, dₖ`,
`(c without 'd₁', …, 'dₖ')`. -/
syntax "(" st_strsort st_without ")" : st_strsort
syntax "without " char,+ : st_without

syntax ident " : " st_strsort (" : " char)? : st_tfield

syntax "sort " ident " = " st_strsort : st_sortdef
/-- A union written as in SchemaTypes2, `sort X = | c₁ | … | cₙ`. A single alternative is the sort
itself. -/
syntax "sort " ident " = " (" | " st_strsort)+ : st_sortdef

syntax ident : st_atom
syntax str : st_atom

syntax ident "(" st_atom,* ")" : st_predapp

syntax "true" : st_formula
syntax st_predapp : st_formula

syntax ident " : " st_strsort : st_formal

syntax ident,+ " -> " ident,+ : st_fundep

syntax "(" st_formal,* (" | " st_predapp,+)? ")" (" where " sepBy1(st_fundep, "; "))? : st_sig

syntax st_strsort : st_sort
syntax "prf " st_formula : st_sort
syntax "pred " st_sig : st_sort

syntax "*" : st_kind
syntax "*" noWs "*" : st_kind
syntax "(" st_kind ")" : st_kind
syntax:10 st_kind:11 " -> " st_kind:10 : st_kind
syntax:10 "(" ident " : " st_sort ")" " -> " st_kind:10 : st_kind
syntax:10 st_sort " -> " st_kind:10 : st_kind

syntax ident (" : " st_strsort)? : st_key

syntax ident " : " st_ty : st_field

syntax ident st_sig : st_preddef

syntax "type " ident " = " st_ty : st_typedef

syntax st_atom : st_arg
syntax "!" st_ty : st_arg

/-- Dictionary `{ [x₁ : c₁, …, xₙ : cₙ] φ₁, …, φₖ : τ }`: every string that satisfies the guards is
covered (the total reading). Without guards, it is a subset dictionary whose keys are any strings
of their sorts. -/
syntax "{" "[" st_key,+ "]" st_formula,* " : " st_ty "}" : st_ty
/-- Subset dictionary `{ [x₁ : c₁, …, xₙ : cₙ] in φ₁, …, φₖ : τ }`: the keys present are some of
the strings that satisfy the guards `φ₁, …, φₖ`. -/
syntax "{" "[" st_key,+ "]" " in " st_formula,+ " : " st_ty "}" : st_ty
/-- Record `{ ℓ₁ : τ₁, …, ℓₙ : τₙ }`. -/
syntax "{" st_field,+ "}" : st_ty
/-- String refinement `{ x : c | φ }`. -/
syntax "{" ident " : " st_strsort " | " st_formula "}" : st_ty
/-- Index-to-type abstraction `(x : q) => τ`. -/
syntax "(" ident " : " st_sort ")" " => " st_ty : st_ty
/-- Type-to-type abstraction `(X :: κ) => τ`. -/
syntax "(" ident " :: " st_kind ")" " => " st_ty : st_ty
/-- Anonymous index-to-type abstraction `q => τ`. -/
syntax st_sort " => " st_ty : st_ty
/-- The type of all strings, `{ _ : str | true }`. -/
syntax "str" : st_ty
/-- The type of the nonempty strings, `{ _ : str+ | true }`. -/
syntax "str" noWs "+" : st_ty
/-- The type of one string, `{ _ : "s" | true }`. -/
syntax str : st_ty
/-- A type variable. -/
syntax ident : st_ty
/-- Type definitions `type X₁ = τ₁ … type Xₙ = τₙ in σ`. -/
syntax st_typedef* " in " st_ty : st_ty
/-- Parentheses, and application `(τ r₁ … rₙ)` where each `rᵢ` is an atom or `!σ`. -/
syntax "(" st_ty st_arg* ")" : st_ty

/-- Declarations of predicates, each in scope in the signatures that follow it and in the body of
the schema. -/
syntax "predicates " st_preddef* " end " : st_predblock
/-- A schema: sort definitions, optionally a `predicates` block, and the body. -/
syntax st_sortdef* (st_predblock)? st_ty : st_schema

end SchemaTypes.Surface.DSL
