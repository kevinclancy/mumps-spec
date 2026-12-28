import Lean
import SchemaTypes.Surface.Correctness
import SchemaTypes.Semantics.Observable
import SchemaTypes.Surface.DSL.Syntax

/-!
# Elaboration of the concrete syntax

This file turns the concrete syntax of `SchemaTypes.Surface.DSL.Syntax` into the abstract syntax
of `SchemaTypes.Surface.Syntax`. It resolves names to de Bruijn indices or declared predicates
(a local binder shadows a declared predicate of the same name), expands the derived forms
(section "Concrete syntax and derived forms" of `doc/surface-and-core.tex`), and reports scope
errors at the identifier that caused them. Sort definitions `sort X = c` are expanded where `X` is
used, after checking that `c` is well formed.

It provides the following commands:

* `schema Name := S` (after `open SchemaTypes.Surface.DSL`) checks that `S` is a schema whose
  predicates are all observable, and defines `Name : Schema` along with the theorems
  `Name.hasKind : HasKind Name.preds [] [] Name.body κ`, `Name.isSchema : IsSchema Name` and
  `Name.observable : Name.observable = true`, and, for each sort definition `sort X = c`,
  `Name.X : StrSort` with `Name.X.wf : Name.X.Wf`. The kernel checks these theorems by evaluating
  the checkers, so they do not depend on the elaborator. `schema (unobservable) Name := S` skips the
  observability check, for schemas kept to test the kind checker.
* `#kind τ` prints the kind of the closed type `τ`.
* `#check_schema S` checks that `S` is a schema and prints the kind of its body.
* `st% τ` is a term of type `Ty`, which is not kind checked.
-/

namespace SchemaTypes.Surface

deriving instance Lean.ToExpr for Slot
deriving instance Lean.ToExpr for Atom
deriving instance Lean.ToExpr for PredApp
deriving instance Lean.ToExpr for Formula
deriving instance Lean.ToExpr for StrSort
deriving instance Lean.ToExpr for FunDep
deriving instance Lean.ToExpr for PredSig
deriving instance Lean.ToExpr for IdxSort
deriving instance Lean.ToExpr for Entry
deriving instance Lean.ToExpr for Kind
deriving instance Lean.ToExpr for DictMode
deriving instance Lean.ToExpr for Branch
deriving instance Lean.ToExpr for Clause
deriving instance Lean.ToExpr for Root
deriving instance Lean.ToExpr for Family
deriving instance Lean.ToExpr for Ty
deriving instance Lean.ToExpr for Schema
deriving instance Lean.ToExpr for NAtom
deriving instance Lean.ToExpr for NApp
deriving instance Lean.ToExpr for NClause
deriving instance Lean.ToExpr for NTy

namespace DSL

open Lean Elab Command Term Meta

/-! ## Scopes -/

/-- A binder of the index level, as seen by name resolution. -/
inductive Binder where
  /-- An index variable, which occupies a de Bruijn slot, with its sort if it is a string. -/
  | var (x : String) (c : Option StrSort)
  /-- A named proof parameter, which occupies no slot. -/
  | prf (x : String)

/-- The names in scope: the declared predicates, in declaration order, and the index and type
variables, innermost first. -/
structure Scope where
  globs : List String := []
  idx : List Binder := []
  tys : List String := []
  /-- The defined string sorts, latest first. -/
  sorts : List (String × StrSort) := []

/-- The name hint for an anonymous binder. No identifier can refer to it. -/
def anonName : String := "_"

def identName (x : Ident) : String := x.getId.eraseMacroScopes.toString

/-- Add the string variable `x : c`. -/
def Scope.pushStr (sc : Scope) (x : String) (c : StrSort) : Scope :=
  { sc with idx := .var x (some c) :: sc.idx }
/-- Add the index variable `x : q`. -/
def Scope.pushVar (sc : Scope) (x : String) : IdxSort → Scope
  | .str c => sc.pushStr x c
  | .pred _ => { sc with idx := .var x none :: sc.idx }
def Scope.pushPrf (sc : Scope) (x : String) : Scope := { sc with idx := .prf x :: sc.idx }
def Scope.pushTy (sc : Scope) (X : String) : Scope := { sc with tys := X :: sc.tys }

/-- The atom that `name` refers to, and its sort if it is a string: an index variable, or else a
declared predicate. `none` if the name is not bound. Errors are reported at `x`. -/
def Scope.lookupIdx (sc : Scope) (x : Ident) (name : String) :
    CoreM (Option (Atom × Option StrSort)) :=
  go sc.idx 0
where
  go : List Binder → Nat → CoreM (Option (Atom × Option StrSort))
    | [], _ => pure ((sc.globs.idxOf? name).map fun i => (.glob i, none))
    | .var y c :: bs, n => if y == name then pure (some (.var n, c)) else go bs (n + 1)
    | .prf y :: bs, n =>
      if y == name then
        throwErrorAt x "'{name}' names a proof. Proofs cannot be passed explicitly: \
          proof parameters are discharged automatically when an index is applied"
      else go bs n

/-- The field `ℓ` of the atom `e`, which is written `s` and has the sort `c`, and the sort of the
field. Errors are reported at `x`. -/
def resolveField (x : Ident) (s : String) (e : Atom) (c : Option StrSort) (ℓ : String) :
    CoreM (Atom × Option StrSort) := do
  let some c := c | throwErrorAt x "'{s}' is a predicate, so it has no field '{ℓ}'"
  match c.slots.lookup ℓ with
  | some f => return (.proj e f, c.proj f)
  | none =>
    let fields := (c.slots.map Prod.fst).filter (· != anonName)
    let which := if fields.isEmpty then "which is not a sort of tuples"
      else s!"whose fields are {", ".intercalate fields}"
    throwErrorAt x "'{s}' has no field '{ℓ}': its sort is {Pretty.ppStrSort c}, {which}"

/-- The atom that the identifier `x` refers to: an index variable or a declared predicate, or, for
a dotted identifier `y.ℓ₁.….ℓₖ`, a field of the variable `y`. With its sort, if it is a string. -/
def Scope.resolveIdxSort (sc : Scope) (x : Ident) : CoreM (Atom × Option StrSort) := do
  if let some r ← sc.lookupIdx x (identName x) then return r
  match x.getId.eraseMacroScopes.components.map (·.toString (escape := false)) with
  | y :: ℓ :: ℓs =>
    let some (e, c) ← sc.lookupIdx x y
      | throwErrorAt x "unbound index variable '{y}' in '{identName x}'"
    let (e, c, _) ← (ℓ :: ℓs).foldlM (init := (e, c, y)) fun (e, c, s) ℓ => do
      let (e, c) ← resolveField x s e c ℓ
      return (e, c, s!"{s}.{ℓ}")
    return (e, c)
  | _ => throwErrorAt x "unbound index variable '{identName x}'"

def Scope.resolveIdx (sc : Scope) (x : Ident) : CoreM Atom := return (← sc.resolveIdxSort x).1

/-- The de Bruijn index of the type variable `X`. -/
def Scope.resolveTy (sc : Scope) (X : Ident) : CoreM Nat :=
  match sc.tys.idxOf? (identName X) with
  | some n => pure n
  | none =>
    if sc.idx.any (fun | .var y _ | .prf y => y == identName X) || identName X ∈ sc.globs then
      throwErrorAt X "'{identName X}' is an index variable, not a type. An index-to-type operator \
        is applied to an index by writing (T {identName X})"
    else
      throwErrorAt X "unbound type variable '{identName X}'"

/-! ## Index level -/

/-- Check that a list of binders has distinct names. -/
def checkDistinct (what : String) (xs : List Ident) : CoreM Unit := do
  let mut seen : List String := []
  for x in xs do
    if identName x ∈ seen then
      throwErrorAt x "duplicate {what} '{identName x}'"
    seen := identName x :: seen

/-- Check that a definition does not take the name of a built-in string sort: where a sort or a
type is expected, the name would still mean the built-in sort. -/
def checkNotBuiltin (x : Ident) : CoreM Unit :=
  if identName x ∈ ["str", "num", "pos"] then
    throwErrorAt x "'{identName x}' is a built-in string sort, so it cannot be defined"
  else pure ()

/-- The name of a tuple field, and whether it is optional, `x?`. -/
def tupleField (x : Ident) : Ident × Bool :=
  let s := identName x
  if s.endsWith "?" then (mkIdentFrom x (.mkSimple (s.dropEnd 1).toString), true) else (x, false)

/-- Check that a field that cannot be absent is not written `x?`. -/
def checkRequired (x : Ident) (why : String) : CoreM Unit :=
  if (tupleField x).2 then throwErrorAt x "the field '{identName x}' cannot be optional: {why}"
  else pure ()

mutual
partial def elabStrSort (sc : Scope) : TSyntax `st_strsort → CoreM StrSort
  | `(st_strsort| str) => pure .str
  | `(st_strsort| str+) => pure .strPlus
  | `(st_strsort| num) => pure (.num false)
  | `(st_strsort| pos) => pure (.num true)
  | `(st_strsort| $s:str) => pure (.lit s.getString)
  | `(st_strsort| $X:ident) =>
    match sc.sorts.lookup (identName X) with
    | some c => pure c
    | none => throwErrorAt X "unknown string sort '{identName X}'; a sort is defined with \
        'sort {identName X} = …' at the beginning of a schema"
  | `(st_strsort| tuple $[$d?:char]? { $fs,* }) => elabTuple sc d? fs.getElems.toList
  | `(st_strsort| ( $c | $cs|* )) =>
    return .union ((← elabStrSort sc c) :: (← cs.getElems.toList.mapM (elabStrSort sc)))
  | `(st_strsort| ( | $cs|* )) => return .union (← cs.getElems.toList.mapM (elabStrSort sc))
  | `(st_strsort| ( $c $w:st_without )) =>
    match w with
    | `(st_without| without $ds,*) =>
      return .without (← elabStrSort sc c) (ds.getElems.toList.map (·.getChar))
    | stx => throwErrorAt stx "unexpected excluded characters"
  | `(st_strsort| ( $c $w:st_from )) =>
    match w with
    | `(st_from| from $ds,*) =>
      return .only (← elabStrSort sc c) (ds.getElems.toList.map (·.getChar))
    | stx => throwErrorAt stx "unexpected allowed characters"
  | stx@`(st_strsort| tuple + { $fs,* }) => elabNumTuple sc stx fs.getElems.toList
  | stx@`(st_strsort| tagged $s:str { $fs,* }) => elabTagged sc stx s fs.getElems.toList
  | stx => throwErrorAt stx "unexpected string sort"

/-- A tag and what follows it, `tagged "s" { x : c }`: a tuple in which each character of `s` is the
delimiter after an empty, anonymous field. -/
partial def elabTagged (sc : Scope) (stx : TSyntax `st_strsort) (s : StrLit)
    (fs : List (TSyntax `st_tfield)) : CoreM StrSort := do
  let [f] := fs
    | throwErrorAt stx "'tagged' has one field, which is what follows the tag; for more fields, give \
        it the sort of a tuple"
  let (x, c) ← match f with
    | `(st_tfield| $x:ident : $c) => pure (x, ← elabStrSort sc c)
    | `(st_tfield| $_:ident : $_ : $e:char) =>
      throwErrorAt e "the field of 'tagged' is not followed by a delimiter"
    | stx => throwErrorAt stx "unexpected tuple field"
  checkRequired x "it is all that follows the tag"
  match s.getString.toList with
  | [] => throwErrorAt s "a tag cannot be the empty string"
  | δ :: δs =>
    let rec rest (δ : Char) : List Char → List (Char × Bool × String × StrSort)
      | [] => [(δ, false, identName x, c)]
      | δ' :: δs => (δ, false, anonName, .lit "") :: rest δ' δs
    return .tuple anonName (.lit "") (rest δ δs)

/-- A tuple `tuple + { x : num, y : c }`. -/
partial def elabNumTuple (sc : Scope) (stx : TSyntax `st_strsort)
    (fs : List (TSyntax `st_tfield)) : CoreM StrSort := do
  let fields ← fs.mapM fun (f : TSyntax `st_tfield) => do
    match f with
    | `(st_tfield| $x:ident : $c) => return (x, c, ← elabStrSort sc c)
    | `(st_tfield| $_:ident : $_ : $e:char) =>
      throwErrorAt e "the fields of 'tuple +' have no delimiter between them"
    | stx => throwErrorAt stx "unexpected tuple field"
  checkDistinct "tuple field" (fields.map (·.1))
  for (x, _) in fields do checkRequired x "no delimiter comes before it"
  match fields with
  | [(x, _, .num pos), (y, _, c)] => return .numTuple (identName x) pos (identName y) c
  | [(x, stx, c), _] => throwErrorAt stx "the first field of 'tuple +' is a number: '{identName x}' \
      must have the sort num or pos, not {Pretty.ppStrSort c}"
  | _ => throwErrorAt stx "'tuple +' has two fields: a number, and what follows it"

/-- A tuple `tuple δ? { f₁, …, fₙ }`. With a delimiter `δ` for the whole tuple, no field gives its
own; otherwise each field but the last gives the delimiter that follows it. -/
partial def elabTuple (sc : Scope) (d? : Option (TSyntax `char)) (fs : List (TSyntax `st_tfield)) :
    CoreM StrSort := do
  let fields ← fs.mapM fun (f : TSyntax `st_tfield) => do
    match f with
    | `(st_tfield| $x:ident : $c $[: $e?:char]?) =>
      let (x', o) := tupleField x
      return (x', x, o, ← elabStrSort sc c, e?)
    | stx => throwErrorAt stx "unexpected tuple field"
  checkDistinct "tuple field" (fields.map (·.1))
  if let (_, x, _) :: rest := fields then
    checkRequired x "no delimiter comes before it"
    let mut seen : Option Ident := none
    for (x', x, o, _) in rest do
      if let some y := seen then
        unless o do
          throwErrorAt x "the field '{identName x}' comes after the optional field '{identName y}', \
            so it must be optional too: write '{identName x}? : …'"
      if o then seen := some x'
  let n := fields.length
  let delims ← (fields.zipIdx.mapM fun ((_, x, _, _, e?), i) => do
    match d?, e? with
    | some d, none => return d.getChar
    | some d, some e => throwErrorAt e "the tuple has the delimiter {d.getChar.quote} between all \
        of its fields, so the field '{identName x}' cannot give its own"
    | none, some e =>
      if i + 1 == n then
        throwErrorAt e "the last field of a tuple is not followed by a delimiter"
      else return e.getChar
    | none, none =>
      if i + 1 == n then return ' ' -- unused: the last field has no delimiter
      else throwErrorAt x "the field '{identName x}' needs a delimiter: write \
        '{identName x} : c : δ', or give one delimiter for the whole tuple after 'tuple'")
  match fields with
  | [] => throwError "a tuple has at least one field"
  | (x, _, _, c, _) :: rest =>
    -- the delimiter that precedes each later field is the one that follows the field before it
    let rest := (delims.zip rest).map fun (δ, (y, _, o, e, _)) => (δ, o, identName y, e)
    return .tuple (identName x) c rest
end

def elabAtom (sc : Scope) : TSyntax `st_atom → CoreM Atom
  | `(st_atom| $x:ident) => sc.resolveIdx x
  | `(st_atom| $s:str) => pure (.lit s.getString)
  | stx => throwErrorAt stx "unexpected atom"

def elabPredApp (sc : Scope) : TSyntax `st_predapp → CoreM PredApp
  | `(st_predapp| $P:ident ( $es,* )) => do
    return ⟨← sc.resolveIdx P, ← es.getElems.toList.mapM (elabAtom sc)⟩
  | stx => throwErrorAt stx "unexpected predicate application"

def elabFormula (sc : Scope) : TSyntax `st_formula → CoreM Formula
  | `(st_formula| true) => pure .true
  | `(st_formula| $α:st_predapp) => return .app (← elabPredApp sc α)
  | stx => throwErrorAt stx "unexpected formula"

/-- The string of a `case`, and its sort. -/
def elabScrutinee (sc : Scope) (stx : TSyntax `st_atom) : CoreM (Atom × StrSort) := do
  match stx with
  | `(st_atom| $x:ident) =>
    match ← sc.resolveIdxSort x with
    | (e, some c) => return (e, c)
    | (_, none) => throwErrorAt x "'{identName x}' is a predicate; a case needs a string"
  | _ => throwErrorAt stx "a case needs a variable or a field of one"

mutual
partial def elabClause (sc : Scope) : TSyntax `st_clause → CoreM Clause
  | `(st_clause| $φ:st_formula) => return .holds (← elabFormula sc φ)
  | `(st_clause| ( $ψ:st_clause )) => elabClause sc ψ
  | `(st_clause| case $e:st_atom $bs:st_branches) => do
    let (a, c) ← elabScrutinee sc e
    match bs with
    | `(st_branches| of $bs:st_branch*) => return .cases a (← elabBranches sc c bs.toList)
    | stx => throwErrorAt stx "unexpected branches"
  | stx => throwErrorAt stx "unexpected clause"

/-- The branches of a `case` on a string of sort `c`. The branch `_` becomes one branch for each
alternative of `c` that the others do not cover. -/
partial def elabBranches (sc : Scope) (c : StrSort) (stxs : List (TSyntax `st_branch)) :
    CoreM (List (Branch Clause)) := do
  -- the branches as written: the sort, the variable and the clauses, or no sort for `_`
  let parsed ← stxs.mapM fun (b : TSyntax `st_branch) => do
    if b.raw.isOfKind ``branchRest then
      return (b, (none : Option StrSort), anonName, b.raw[3].getSepArgs)
    else
      let x? := b.raw[2].getOptional?
      let x := match x? with
        | some x => if x[0].isIdent then identName ⟨x[0]⟩ else anonName
        | none => anonName
      return (b, some (← elabStrSort sc ⟨b.raw[1]⟩), x, b.raw[4].getSepArgs)
  let rest := c.uncovered (.union (parsed.filterMap (·.2.1)))
  let mut seenRest := false
  let mut out : List (Branch Clause) := []
  for (b, d?, x, ψs) in parsed do
    let branch (d : StrSort) : CoreM (Branch Clause) :=
      return ⟨x, d, ← ψs.toList.mapM fun ψ => elabClause (sc.pushStr x d) ⟨ψ⟩⟩
    match d? with
    | some d => out := out ++ [← branch d]
    | none =>
      if seenRest then throwErrorAt b "a case has at most one branch '_'"
      if rest.isEmpty then throwErrorAt b "the other branches cover every string of the case, so \
        the branch '_' covers nothing"
      seenRest := true
      out := out ++ (← rest.mapM branch)
  return out
end

def elabFormal (sc : Scope) : TSyntax `st_formal → CoreM (Ident × StrSort)
  | `(st_formal| $x:ident : $c) => return (x, ← elabStrSort sc c)
  | stx => throwErrorAt stx "unexpected formal"

/-- A functional dependency among the formals `names`: each side becomes a list of positions. -/
def elabFunDep (names : List String) : TSyntax `st_fundep → CoreM FunDep
  | `(st_fundep| $xs:ident,* -> $ys:ident,*) => do
    let pos (x : Ident) : CoreM Nat :=
      match names.idxOf? (identName x) with
      | some i => pure i
      | none => throwErrorAt x "'{identName x}' is not a formal of the signature; a functional \
          dependency relates the formals of its own predicate"
    return ⟨← xs.getElems.toList.mapM pos, ← ys.getElems.toList.mapM pos⟩
  | stx => throwErrorAt stx "unexpected functional dependency"

def elabSig (sc : Scope) : TSyntax `st_sig → CoreM PredSig
  | `(st_sig| ( $fs,* $[| $rs?,*]? ) $[where $fds?;*]?) => do
    let formals ← fs.getElems.toList.mapM (elabFormal sc)
    checkDistinct "formal" (formals.map Prod.fst)
    -- the first formal is variable 0
    let sc' := { sc with idx := formals.map (fun (x, c) => .var (identName x) (some c)) ++ sc.idx }
    let reqs ← match rs? with
      | some rs => rs.getElems.toList.mapM (elabPredApp sc')
      | none => pure []
    let names := formals.map fun (x, _) => identName x
    let fds ← match fds? with
      | some fds => fds.getElems.toList.mapM (elabFunDep names)
      | none => pure []
    return { formals := formals.map fun (x, c) => (identName x, c), reqs, fds }
  | stx => throwErrorAt stx "unexpected signature"

/-- A sort as written: either the sort of an index variable, or a proof sort. -/
inductive ElabSort where
  | idx (q : IdxSort)
  | prf (φ : Formula)

def elabSort (sc : Scope) : TSyntax `st_sort → CoreM ElabSort
  | `(st_sort| $c:st_strsort) => return .idx (.str (← elabStrSort sc c))
  | `(st_sort| prf $φ) => return .prf (← elabFormula sc φ)
  | `(st_sort| pred $S) => return .idx (.pred (← elabSig sc S))
  | stx => throwErrorAt stx "unexpected sort"

/-! ## Kinds -/

partial def elabKind (sc : Scope) : TSyntax `st_kind → CoreM Kind
  | `(st_kind| *) => pure .star
  | `(st_kind| **) => pure .starPlus
  | `(st_kind| ( $κ )) => elabKind sc κ
  | `(st_kind| $κ:st_kind -> $ρ) => return .arrow (← elabKind sc κ) (← elabKind sc ρ)
  | `(st_kind| ( $x:ident : $q ) -> $κ) => do
    match ← elabSort sc q with
    | .idx q => return .all (identName x) q (← elabKind (sc.pushVar (identName x) q) κ)
    | .prf φ => return .imp φ (← elabKind (sc.pushPrf (identName x)) κ)
  | `(st_kind| $q:st_sort -> $κ) => do
    match ← elabSort sc q with
    | .idx q => return .all anonName q (← elabKind (sc.pushVar anonName q) κ)
    | .prf φ => return .imp φ (← elabKind sc κ)
  | stx => throwErrorAt stx "unexpected kind"

/-! ## Types -/

/-- `{[x₁ : c₁]  … {[xₙ : cₙ] gs : body}}`, every dictionary of mode `m`: the guards belong to the
innermost dictionary.

The outer dictionaries share the mode of the innermost one. For a total dictionary this matters:
`{ [x, y] R(x, y) : τ }` requires every `x` for which some `y` satisfies `R(x, y)` to be covered,
which a subset outer dictionary would not. For a subset dictionary either mode would do, since the
inner dictionary admits the empty instance. -/
def mkDictChain (m : DictMode) : List (String × StrSort) → List Formula → Ty → Ty
  | [], _, body => body
  | [(x, c)], gs, body => .dict x c m gs body
  | (x, c) :: ks, gs, body => .dict x c m [] (mkDictChain m ks gs body)

def elabKey (sc : Scope) : TSyntax `st_key → CoreM (Ident × StrSort)
  | `(st_key| $x:ident $[: $c?]?) => do
    match c? with
    | some c =>
      let d ← elabStrSort sc c
      -- not needed for soundness, but `a^b` and `a^b^` would be two keys with the same fields
      if d.hasOptional then
        throwErrorAt c "the sort of a key cannot have optional fields: two different keys could have \
          the same fields"
      return (x, d)
    | none => return (x, .str)
  | stx => throwErrorAt stx "unexpected dictionary key"

/-- An entry of a node type, elaborated. -/
private inductive NodeEntry where
  | root (r : Root (List Clause))
  | field (l : String) (τ : Ty)
  | fam (F : Family Formula Ty)

/-- A label written as a string literal. -/
def elabLabel (l : StrLit) : CoreM String := do
  if l.getString.isEmpty then
    throwErrorAt l "a label cannot be the empty string: MUMPS has no empty subscripts"
  return l.getString

mutual

partial def elabTy (sc : Scope) : TSyntax `st_ty → CoreM Ty
  | `(st_ty| { $es,* }) => elabNode sc es.getElems.toList
  | `(st_ty| { $x:ident : $c | $ψs,* }) => do
    let c ← elabStrSort sc c
    let sc' := sc.pushStr (identName x) c
    return .refine (identName x) c (← ψs.getElems.toList.mapM (elabClause sc'))
  | `(st_ty| ( $x:ident : $q ) => $τ) => do
    match ← elabSort sc q with
    | .idx q => return .ilam (identName x) q (← elabTy (sc.pushVar (identName x) q) τ)
    | .prf φ => return .plam φ (← elabTy (sc.pushPrf (identName x)) τ)
  | `(st_ty| ( $X:ident :: $κ ) => $τ) => do
    checkNotBuiltin X
    return .tlam (identName X) (← elabKind sc κ) (← elabTy (sc.pushTy (identName X)) τ)
  | `(st_ty| $q:st_sort => $τ) => do
    match ← elabSort sc q with
    | .idx q => return .ilam anonName q (← elabTy (sc.pushVar anonName q) τ)
    | .prf φ => return .plam φ (← elabTy sc τ)
  | `(st_ty| str) => pure (.refine anonName .str [])
  | `(st_ty| str+) => pure (.refine anonName .strPlus [])
  | `(st_ty| num) => pure (.refine anonName (.num false) [])
  | `(st_ty| pos) => pure (.refine anonName (.num true) [])
  | `(st_ty| $s:str) => pure (.refine anonName (.lit s.getString) [])
  | `(st_ty| $X:ident) => return .var (← sc.resolveTy X)
  | `(st_ty| $defs:st_typedef* in $τ) => elabLets sc defs.toList τ
  | `(st_ty| ( $τ $args* )) => do
    args.foldlM (init := ← elabTy sc τ) fun acc arg => do
      match arg with
      | `(st_arg| $e:st_atom) => return .iapp acc (← elabAtom sc e)
      | `(st_arg| ! $σ) => return .tapp acc (← elabTy sc σ)
      | stx => throwErrorAt stx "unexpected argument"
  | stx => throwErrorAt stx "unexpected type"

/-- A key family `[x₁ : c₁, …, xₙ : cₙ] φ₁, …, φₖ : τ` of mode `m`: the family over `x₁`, whose
values are a chain of `n - 1` dictionaries (`mkDictChain`). -/
partial def elabFam (sc : Scope) (m : DictMode) (keys : List (TSyntax `st_key))
    (gs : List (TSyntax `st_formula)) (τ : TSyntax `st_ty) : CoreM (Family Formula Ty) := do
  let keyNames := (← keys.mapM (elabKey sc)).map fun (x, c) => (identName x, c)
  let inner := keyNames.foldl (fun sc (x, c) => sc.pushStr x c) sc
  let guards ← gs.mapM (elabFormula inner)
  let body ← elabTy inner τ
  match keyNames with
  | [] => throwError "a key family has at least one key"
  | [(x, c)] => return ⟨x, c, m, guards, body⟩
  | (x, c) :: ks => return ⟨x, c, m, [], mkDictChain m ks guards body⟩

/-- An optional field `ℓ? : τ`, the subset family `[_ : "ℓ"] : τ`. -/
partial def elabOptField (sc : Scope) (l : String) (τ : TSyntax `st_ty) :
    CoreM (Family Formula Ty) :=
  return ⟨anonName, .lit l, .subset, [], ← elabTy (sc.pushStr anonName (.lit l)) τ⟩

/-- A node type `{ e₁, …, eₙ }`. The root must be a string type, and the labels distinct. -/
partial def elabNode (sc : Scope) (es : List (TSyntax `st_entry)) : CoreM Ty := do
  let entries ← es.mapM fun (e : TSyntax `st_entry) => do
    match e with
    | `(st_entry| $l:ident : $τ) =>
      let l := identName l
      -- `?` is a letter of Lean identifiers, so the mark of an optional field is part of the token
      if l.endsWith "?" then
        return (e, NodeEntry.fam (← elabOptField sc (String.ofList l.toList.dropLast) τ))
      return (e, .field l (← elabTy sc τ))
    | `(st_entry| $l:str : $τ) => return (e, .field (← elabLabel l) (← elabTy sc τ))
    | `(st_entry| @ : $τ) => return (e, .root (← elabRoot sc true τ))
    | `(st_entry| @? : $τ) => return (e, .root (← elabRoot sc false τ))
    | `(st_entry| [ $keys,* ] in $gs,* : $τ) =>
      return (e, .fam (← elabFam sc .subset keys.getElems.toList gs.getElems.toList τ))
    | `(st_entry| [ $keys,* ] $gs,* : $τ) =>
      -- without guards, a family is a subset family: its keys are any strings of their sorts
      let m := if gs.getElems.isEmpty then .subset else .total
      return (e, .fam (← elabFam sc m keys.getElems.toList gs.getElems.toList τ))
    | stx =>
      -- `"ℓ"? : τ`, matched by its kind, because a quotation reads `$l:str?` as one name
      if stx.raw.isOfKind ``optField then
        return (e, .fam (← elabOptField sc (← elabLabel ⟨stx.raw[0]⟩) ⟨stx.raw[3]⟩))
      throwErrorAt stx "unexpected entry of a node type"
  let mut root : Option (Root (List Clause)) := none
  let mut fields : List (String × Ty) := []
  let mut fams : List (Family Formula Ty) := []
  let mut labels : List String := []
  for (e, entry) in entries do
    match entry with
    | .root r =>
      if root.isSome then throwErrorAt e "a node type has at most one root"
      root := some r
    | .field l τ =>
      if labels.contains l then throwErrorAt e "duplicate field label '{l}'"
      labels := l :: labels
      fields := fields ++ [(l, τ)]
    | .fam F =>
      if let some l := F.optLabel? then
        if labels.contains l then throwErrorAt e "duplicate field label '{l}'"
        labels := l :: labels
      fams := fams ++ [F]
  return .node root fields fams

/-- The root `@ : τ` (`required`) or `@? : τ`: `τ` must be a string type, `{ x : c | ψ }`, `c` or
a string literal. -/
partial def elabRoot (sc : Scope) (required : Bool) (τ : TSyntax `st_ty) :
    CoreM (Root (List Clause)) := do
  match ← elabTy sc τ with
  | .refine x c ψs => return ⟨x, c, ψs, required⟩
  | _ => throwErrorAt τ "the root of a node type holds a string, so its type must be a string \
      type, such as str or \{ x : c | φ }"

/-- `type X₁ = τ₁ … type Xₙ = τₙ in σ`: each `Xᵢ` is in scope in the definitions after it. -/
partial def elabLets (sc : Scope) : List (TSyntax `st_typedef) → TSyntax `st_ty → CoreM Ty
  | [], σ => elabTy sc σ
  | d :: ds, σ => do
    match d with
    | `(st_typedef| type $X:ident = $τ) =>
      checkNotBuiltin X
      let τ ← elabTy sc τ
      let σ ← elabLets (sc.pushTy (identName X)) ds σ
      return .tlet (identName X) τ σ
    | stx => throwErrorAt stx "unexpected type definition"

end

/-! ## Schemas -/

def elabPredDef : TSyntax `st_preddef → CoreM (Ident × TSyntax `st_sig)
  | `(st_preddef| $P:ident $S) => pure (P, S)
  | stx => throwErrorAt stx "unexpected predicate definition"

/-- Sort definitions `sort X₁ = c₁ … sort Xₙ = cₙ`, which must have distinct names. Each sort may
use the ones defined before it, and must be well formed. -/
def elabSortDefs (defs : List (TSyntax `st_sortdef)) : CoreM Scope := do
  let mut sc : Scope := {}
  for d in defs do
    let (X, c) ← match d with
      | `(st_sortdef| sort $X:ident = $c:st_strsort) => pure (X, ← elabStrSort sc c)
      | `(st_sortdef| sort $X:ident = $[| $cs]*) =>
        match cs.toList with
        | [c] => pure (X, ← elabStrSort sc c)
        | cs => pure (X, .union (← cs.mapM (elabStrSort sc)))
      | stx => throwErrorAt stx "unexpected sort definition"
    checkNotBuiltin X
    if (sc.sorts.lookup (identName X)).isSome then
      throwErrorAt X "duplicate sort '{identName X}'"
    if let .error msg := checkStrSort c then
      throwErrorAt d "in the definition of {identName X}: {msg}"
    sc := { sc with sorts := (identName X, c) :: sc.sorts }
  return sc

/-- `predicates P₁ S₁ … Pₙ Sₙ end τ` declares the predicates `P₁, …, Pₙ`, which must have distinct
names. Each is in scope in the signatures that follow it and in `τ`. Sort definitions may precede
it. -/
def elabSchemaSorts : TSyntax `st_schema → CoreM (Schema × List (String × StrSort))
  | `(st_schema| $sdefs:st_sortdef* $[$pb?:st_predblock]? $τ:st_ty) => do
    let mut sc : Scope ← elabSortDefs sdefs.toList
    let defs ← match pb? with
      | none => pure []
      | some pb =>
        match pb with
        | `(st_predblock| predicates $defs* end) => defs.toList.mapM elabPredDef
        | stx => throwErrorAt stx "unexpected predicates block"
    checkDistinct "predicate" (defs.map Prod.fst)
    let mut preds := #[]
    for (P, S) in defs do
      preds := preds.push (identName P, ← elabSig sc S)
      sc := { sc with globs := sc.globs ++ [identName P] }
    return (⟨preds.toList, ← elabTy sc τ⟩, sc.sorts.reverse)
  | stx => throwErrorAt stx "unexpected schema"

/-- The schema, without the sorts that it defines. -/
def elabSchema (stx : TSyntax `st_schema) : CoreM Schema := return (← elabSchemaSorts stx).1

/-! ## Commands -/

/-- `st% τ` is the abstract syntax of the closed type `τ`. It is not kind checked. -/
elab "st% " τ:st_ty : term => do
  let ty ← elabTy {} τ
  return toExpr ty

/-- `#kind τ` prints the kind of the closed type `τ`, or explains why it has none. -/
elab "#kind " τ:st_ty : command => do
  let ty ← liftCoreM (elabTy {} τ)
  match kindOf [] [] [] ty with
  | .ok κ => logInfoAt τ m!"{Pretty.ppKind [] [] κ}"
  | .error msg => throwErrorAt τ msg

/-- `#check_schema S` checks that `S` is a schema and prints the kind of its body. -/
elab "#check_schema " stx:st_schema : command => do
  let S ← liftCoreM (elabSchema stx)
  match checkSchema S with
  | .ok κ => logInfoAt stx m!"schema of kind {Ctx.ppKind [] S.preds κ}"
  | .error msg => throwErrorAt stx msg

/-- `schema Name := S` checks that `S` is a schema whose predicates are all observable
(`SchemaTypes.Surface.Obs`), and defines

* `Name : SchemaTypes.Surface.Schema`, the abstract syntax of `S`;
* `Name.hasKind : HasKind Name.preds [] [] Name.body κ`, where `κ` is the kind of the body;
* `Name.isSchema : IsSchema Name`;
* `Name.normalForm : NTy`, the normal form of the body (`SchemaTypes.Semantics.Normal`);
* `Name.normalize_eq : Name.normalize = some Name.normalForm`;
* `Name.observable : Name.observable = true`;
* for each sort definition `sort X = c`, `Name.X : StrSort` and `Name.X.wf : Name.X.Wf`.

A schema whose body cannot be normalized is rejected. The kind checker ensures that the body of a
schema can be normalized, so this happens only if the evaluation runs out of fuel.

The kernel checks the theorems by evaluating the checkers. `schema (unobservable) Name := S` does
not check observability and does not define `Name.observable`; it is meant for schemas that only
test the kind checker.

`schema` is a scoped keyword: it is available after `open SchemaTypes.Surface.DSL`, and other files
can still use `schema` as an identifier. -/
scoped syntax (name := schemaCmd) (docComment)? "schema " ("(" &"unobservable" ")")? ident " := "
  st_schema : command

@[command_elab schemaCmd] def elabSchemaCmd : CommandElab := fun stx => do
  let `($[$doc?:docComment]? schema $[( unobservable )%$unobs?]? $name:ident := $body) := stx
    | throwUnsupportedSyntax
  let (S, sorts) ← liftCoreM (elabSchemaSorts body)
  let κ ← match checkSchema S with
    | .ok κ => pure κ
    | .error msg => throwErrorAt body msg
  let some N := S.normalize
    | throwErrorAt body "the body of the schema could not be normalized"
  let checkObs := unobs?.isNone
  if checkObs then
    if let .error msg := Obs.observableCheck S then throwErrorAt body msg
  let declName := (← getCurrNamespace) ++ name.getId
  liftTermElabM do
    -- def Name : Schema := …
    addAndCompile <| .defnDecl {
      name := declName, levelParams := [], type := mkConst ``Schema, value := toExpr S,
      hints := .regular 0, safety := .safe }
    enableRealizationsForConst declName
    if let some doc := doc? then
      addDocString declName (mkNullNode #[]) doc
    addDeclarationRangesFromSyntax declName stx name
    addTermInfo' name (mkConst declName) (isBinder := true)
    let reflTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    -- theorem Name.hasKind : HasKind Name.preds [] [] Name.body κ :=
    --   HasKind.of_check (Eq.refl true)
    let hasKindVal := mkAppN (mkConst ``HasKind.of_check)
      #[mkApp (mkConst ``Schema.preds) (mkConst declName), toExpr ([] : Ctx), toExpr ([] : KCtx),
        mkApp (mkConst ``Schema.body) (mkConst declName), toExpr κ, reflTrue]
    let hasKindName := declName ++ `hasKind
    addDecl <| .thmDecl {
      name := hasKindName, levelParams := [], type := ← inferType hasKindVal,
      value := hasKindVal }
    -- theorem Name.isSchema : IsSchema Name :=
    --   IsSchema.of_hasKind (Eq.refl true) Name.hasKind (Eq.refl true)
    let isSchemaVal := mkAppN (mkConst ``IsSchema.of_hasKind)
      #[mkConst declName, toExpr κ, reflTrue, mkConst hasKindName, reflTrue]
    addDecl <| .thmDecl {
      name := declName ++ `isSchema, levelParams := [],
      type := mkApp (mkConst ``IsSchema) (mkConst declName), value := isSchemaVal }
    -- def Name.X : StrSort := … and theorem Name.X.wf : Name.X.Wf, for each `sort X = …`
    for (X, c) in sorts do
      let sortName := declName ++ Name.mkSimple X
      addAndCompile <| .defnDecl {
        name := sortName, levelParams := [], type := mkConst ``StrSort, value := toExpr c,
        hints := .regular 0, safety := .safe }
      enableRealizationsForConst sortName
      addDecl <| .thmDecl {
        name := sortName ++ `wf, levelParams := [],
        type := mkApp (mkConst ``StrSort.Wf) (mkConst sortName),
        value := mkApp2 (mkConst ``StrSort.wf_sound) (mkConst sortName) reflTrue }
    -- def Name.normalForm : NTy := …
    let nfName := declName ++ `normalForm
    addAndCompile <| .defnDecl {
      name := nfName, levelParams := [], type := mkConst ``NTy, value := toExpr N,
      hints := .regular 0, safety := .safe }
    enableRealizationsForConst nfName
    -- theorem Name.normalize_eq : Name.normalize = some Name.normalForm := Eq.refl _
    let optNTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``NTy)
    let someN := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``NTy) (mkConst nfName)
    addDecl <| .thmDecl {
      name := declName ++ `normalize_eq, levelParams := [],
      type := mkApp3 (mkConst ``Eq [Level.one]) optNTy
        (mkApp2 (mkConst ``Schema.normalize) (mkConst declName) (mkConst ``defaultFuel)) someN,
      value := mkApp2 (mkConst ``Eq.refl [Level.one]) optNTy someN }
    -- theorem Name.observable : Name.observable = true := Eq.refl true
    if checkObs then
      addDecl <| .thmDecl {
        name := declName ++ `observable, levelParams := [],
        type := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool)
          (mkApp (mkConst ``Schema.observable) (mkConst declName)) (mkConst ``Bool.true),
        value := reflTrue }

end DSL

end SchemaTypes.Surface
