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
* a dictionary, a record and a string type may be combined into one *node type*
  `{ @ : c, ℓ : τ, [x : c'] φ : σ }`: a root `@` (or optional root `@?`) holding a string at the
  node itself, labelled fields, and key families. A label that is not an identifier is written as
  a string literal, `"0" : τ`. A field that may be absent is written `ℓ? : τ` or `"0"? : τ`;
* a `predicates` block may only begin a schema (category `st_schema`), where it declares the
  predicates that the schema is parameterized by. It is not a type;
* a refinement may have several formulas, `{ x : c | φ₁, …, φₖ }`, and an atom may be a field of a
  tuple, `x.ℓ`;
* string sorts include the sorts of the SchemaTypes2 implementation: character-delimited tuples
  `tuple '|' { a : c₁, b : c₂ }`, whose last fields may be optional, `b? : c₂`; prefix-discriminated
  unions `(c₁ | c₂)`; and `(c without 'd')`.
  Two more sorts describe strings such as `RP200'X`: `(c from 'R', 'I')`, the strings of `c` made of
  those characters only, and `tuple + { n : num, x : c }`, a number followed directly by a string.
  `tagged "E" { x : c }` is a fixed string followed by a string of `c`; it is short for a tuple.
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
/-- Entries of a node type: a root `@ : τ` or `@? : τ`, a field `ℓ : τ` or `"ℓ" : τ`, an
optional field `ℓ? : τ` or `"ℓ"? : τ`, or a key family `[x₁ : c₁, …] φ₁, … : τ`. -/
declare_syntax_cat st_entry (behavior := symbol)
/-- Predicate definitions in a `predicates` block, `P S`. -/
declare_syntax_cat st_preddef (behavior := symbol)
/-- Type definitions, `type X = τ`. -/
declare_syntax_cat st_typedef (behavior := symbol)
/-- Arguments of an application: an atom `e` or a type `!σ`. -/
declare_syntax_cat st_arg (behavior := symbol)
/-- Types. -/
declare_syntax_cat st_ty (behavior := symbol)
/-- Clauses of a refinement: a formula, or a `case`. -/
declare_syntax_cat st_clause (behavior := symbol)
/-- The branches of a `case`, `of | … | …`. A category of its own, so that `of` is the first atom of
a production and not a reserved word of Lean. -/
declare_syntax_cat st_branches (behavior := symbol)
/-- One branch of a `case`, `| c x => ψ₁, …, ψₖ`. -/
declare_syntax_cat st_branch (behavior := symbol)
/-- Fields of a tuple sort, `x : c` or `x : c : 'δ'`, with `x? : c` for an optional field. A question mark
at the end of a Lean identifier is part of the identifier, so the elaborator tells the two apart. -/
declare_syntax_cat st_tfield (behavior := symbol)
/-- The excluded characters of a `without` sort, `without 'd₁', …, 'dₖ'`. A category of its own,
so that `without` is the first atom of a production and not a reserved word of Lean. -/
declare_syntax_cat st_without (behavior := symbol)
/-- The allowed characters of a `from` sort, `from 'd₁', …, 'dₖ'`. A category of its own, like
`st_without`. -/
declare_syntax_cat st_from (behavior := symbol)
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
/-- The canonical numbers, `num`. Not in the specification. -/
syntax "num" : st_strsort
/-- The positive canonical numbers, `pos`. Not in the specification. -/
syntax "pos" : st_strsort
/-- A string sort defined by `sort X = c` earlier in the schema. -/
syntax ident : st_strsort
/-- A character-delimited tuple, `tuple 'δ' { x₁ : c₁, …, xₙ : cₙ }` with the delimiter `δ` between
every two fields, or `tuple { x₁ : c₁ : 'δ₁', …, xₙ : cₙ }` with a delimiter after each field but the
last. The fields at the end may be optional, `xₙ? : cₙ`: a string may stop before an optional field, which
then reads as the empty string. -/
syntax "tuple " (char)? "{" st_tfield,+ "}" : st_strsort
/-- A number and what follows it, `tuple + { x : num, y : c }` or `tuple + { x : pos, y : c }`, without
a delimiter between them. It is named after the operator that reads the number, a unary `+`. -/
syntax "tuple " "+" "{" st_tfield,+ "}" : st_strsort
/-- The tag `s` followed directly by a string of sort `c`, `tagged "s" { x : c }`. It is short for the
tuple `tuple { _ : "" : 'δ₁', …, _ : "" : 'δₖ', x : c }`, where `δ₁ … δₖ` are the characters of `s`: each
is a delimiter after an empty field without a name. -/
syntax "tagged " str "{" st_tfield,+ "}" : st_strsort
/-- A discriminated union `(c₁ | … | cₙ)` of two or more sorts. -/
syntax "(" st_strsort " | " sepBy1(st_strsort, " | ") ")" : st_strsort
/-- A discriminated union written with a leading bar, `(| c₁ | … | cₙ)`, which may have a
single alternative. -/
syntax "(" " | " sepBy1(st_strsort, " | ") ")" : st_strsort
/-- The strings of sort `c` that contain none of the characters `d₁, …, dₖ`,
`(c without 'd₁', …, 'dₖ')`. -/
syntax "(" st_strsort st_without ")" : st_strsort
syntax "without " char,+ : st_without
/-- The strings of sort `c` that contain only the characters `d₁, …, dₖ`, in any order and number,
`(c from 'd₁', …, 'dₖ')`. -/
syntax "(" st_strsort st_from ")" : st_strsort
syntax "from " char,+ : st_from

syntax ident " : " st_strsort (" : " char)? : st_tfield

syntax "sort " ident " = " st_strsort : st_sortdef
/-- A union written as in SchemaTypes2, `sort X = | c₁ | … | cₙ`. A single alternative is the sort
itself. -/
syntax "sort " ident " = " (" | " st_strsort)+ : st_sortdef

/-- An index variable `x` or a declared predicate, or a field `x.ℓ` of a variable whose sort is a
tuple. A dot joins the parts of a Lean identifier, so `x.ℓ` is a single token. -/
syntax ident : st_atom
syntax str : st_atom

syntax ident "(" st_atom,* ")" : st_predapp

syntax "true" : st_formula
syntax st_predapp : st_formula

/-- A clause of a refinement: a formula, or a `case` on the alternatives of a union. A `case`
extends as far to the right as possible; parentheses end it. -/
syntax st_formula : st_clause
/-- `case e of | c₁ x₁ => ψ₁, … | … | cₙ xₙ => ψₙ, …`: the string `e` satisfies the clauses of the
one branch whose sort admits it. -/
syntax "case " st_atom st_branches : st_clause
syntax "(" st_clause ")" : st_clause
syntax "of " st_branch+ : st_branches
/-- A branch `| c x => ψ₁, …, ψₖ`, in which `x` is the string of the `case`, with the sort `c`. The
variable may be omitted. -/
syntax (name := branch) " | " st_strsort (ppSpace Lean.binderIdent)? " => " st_clause,+ : st_branch
/-- The branch `| _ => ψ₁, …, ψₖ`, for each alternative that no other branch covers. -/
syntax (name := branchRest) " | " "_" " => " st_clause,+ : st_branch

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

/-- A field `ℓ : τ`, or an optional field `ℓ? : τ`. A question mark at the end of a Lean identifier
is part of the identifier, so the elaborator tells the two apart. A label that does end with a
question mark is written as a string literal. -/
syntax ident " : " st_ty : st_entry
/-- A field whose label is not an identifier, `"ℓ" : τ`. -/
syntax str " : " st_ty : st_entry
/-- An optional field `"ℓ"? : τ`: the subset key family `[_ : "ℓ"] : τ`, whose only possible key is
`ℓ`. -/
syntax (name := optField) str noWs "?" " : " st_ty : st_entry
/-- The required root `@ : τ`: a string of the string type `τ` is stored at the node itself. -/
syntax "@" " : " st_ty : st_entry
/-- The optional root `@? : τ`: a string of the string type `τ` may be stored at the node itself. -/
syntax "@" noWs "?" " : " st_ty : st_entry
/-- A subset key family `[x₁ : c₁, …, xₙ : cₙ] in φ₁, …, φₖ : τ`: the keys present are some of
the strings that satisfy the guards `φ₁, …, φₖ`. -/
syntax "[" st_key,+ "]" " in " st_formula,+ " : " st_ty : st_entry
/-- A key family `[x₁ : c₁, …, xₙ : cₙ] φ₁, …, φₖ : τ`: every string that satisfies the guards is
covered (the total reading). Without guards, it is a subset family whose keys are any strings of
their sorts. -/
syntax "[" st_key,+ "]" st_formula,* " : " st_ty : st_entry

syntax ident st_sig : st_preddef

syntax "type " ident " = " st_ty : st_typedef

syntax st_atom : st_arg
syntax "!" st_ty : st_arg

/-- Node type `{ e₁, …, eₙ }`: at most one root, fields with distinct labels, and key families.
A dictionary is a node with one key family, `{ [x : c] φ : τ }`, and a record a node with only
fields, `{ ℓ₁ : τ₁, …, ℓₙ : τₙ }`. -/
syntax "{" st_entry,+ "}" : st_ty
/-- String refinement `{ x : c | ψ₁, …, ψₖ }`. Each clause may use the formulas before it. -/
syntax "{" ident " : " st_strsort " | " st_clause,+ "}" : st_ty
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
/-- The type of the canonical numbers, `{ _ : num | true }`. -/
syntax "num" : st_ty
/-- The type of the positive canonical numbers, `{ _ : pos | true }`. -/
syntax "pos" : st_ty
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
