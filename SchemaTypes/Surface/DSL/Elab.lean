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
deriving instance Lean.ToExpr for Ty
deriving instance Lean.ToExpr for Schema
deriving instance Lean.ToExpr for NAtom
deriving instance Lean.ToExpr for NApp
deriving instance Lean.ToExpr for NTy

namespace DSL

open Lean Elab Command Term Meta

/-! ## Scopes -/

/-- A binder of the index level, as seen by name resolution. -/
inductive Binder where
  /-- An index variable, which occupies a de Bruijn slot. -/
  | var (x : String)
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

def Scope.pushVar (sc : Scope) (x : String) : Scope := { sc with idx := .var x :: sc.idx }
def Scope.pushPrf (sc : Scope) (x : String) : Scope := { sc with idx := .prf x :: sc.idx }
def Scope.pushTy (sc : Scope) (X : String) : Scope := { sc with tys := X :: sc.tys }

/-- The atom that the name `x` refers to: an index variable, or else a declared predicate. -/
def Scope.resolveIdx (sc : Scope) (x : Ident) : CoreM Atom :=
  go sc.idx 0
where
  go : List Binder → Nat → CoreM Atom
    | [], _ =>
      match sc.globs.idxOf? (identName x) with
      | some i => pure (.glob i)
      | none => throwErrorAt x "unbound index variable '{identName x}'"
    | .var y :: bs, n => if y == identName x then pure (.var n) else go bs (n + 1)
    | .prf y :: bs, n =>
      if y == identName x then
        throwErrorAt x "'{identName x}' names a proof. Proofs cannot be passed explicitly: \
          proof parameters are discharged automatically when an index is applied"
      else go bs n

/-- The de Bruijn index of the type variable `X`. -/
def Scope.resolveTy (sc : Scope) (X : Ident) : CoreM Nat :=
  match sc.tys.idxOf? (identName X) with
  | some n => pure n
  | none =>
    if sc.idx.any (fun | .var y | .prf y => y == identName X) || identName X ∈ sc.globs then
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

mutual
partial def elabStrSort (sc : Scope) : TSyntax `st_strsort → CoreM StrSort
  | `(st_strsort| str) => pure .str
  | `(st_strsort| str+) => pure .strPlus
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
  | stx => throwErrorAt stx "unexpected string sort"

/-- A tuple `tuple δ? { f₁, …, fₙ }`. With a delimiter `δ` for the whole tuple, no field gives its
own; otherwise each field but the last gives the delimiter that follows it. -/
partial def elabTuple (sc : Scope) (d? : Option (TSyntax `char)) (fs : List (TSyntax `st_tfield)) :
    CoreM StrSort := do
  let fields ← fs.mapM fun (f : TSyntax `st_tfield) => do
    match f with
    | `(st_tfield| $x:ident : $c $[: $e?:char]?) => return (x, ← elabStrSort sc c, e?)
    | stx => throwErrorAt stx "unexpected tuple field"
  checkDistinct "tuple field" (fields.map (·.1))
  let n := fields.length
  let delims ← (fields.zipIdx.mapM fun ((x, _, e?), i) => do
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
  | (x, c, _) :: rest =>
    -- the delimiter that precedes each later field is the one that follows the field before it
    let rest := (delims.zip rest).map fun (δ, (y, e, _)) => (δ, identName y, e)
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
    let sc' := { sc with idx := formals.map (fun (x, _) => .var (identName x)) ++ sc.idx }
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
    | .idx q => return .all (identName x) q (← elabKind (sc.pushVar (identName x)) κ)
    | .prf φ => return .imp φ (← elabKind (sc.pushPrf (identName x)) κ)
  | `(st_kind| $q:st_sort -> $κ) => do
    match ← elabSort sc q with
    | .idx q => return .all anonName q (← elabKind (sc.pushVar anonName) κ)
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
    | some c => return (x, ← elabStrSort sc c)
    | none => return (x, .str)
  | stx => throwErrorAt stx "unexpected dictionary key"

mutual

partial def elabTy (sc : Scope) : TSyntax `st_ty → CoreM Ty
  | `(st_ty| { [ $keys,* ] in $gs,* : $τ }) => elabDict sc .subset keys.getElems.toList gs.getElems.toList τ
  | `(st_ty| { [ $keys,* ] $gs,* : $τ }) =>
    -- without guards, a dictionary is a subset dictionary: its keys are any strings of their sorts
    let m := if gs.getElems.isEmpty then .subset else .total
    elabDict sc m keys.getElems.toList gs.getElems.toList τ
  | `(st_ty| { $fs,* }) => do
    let fs := fs.getElems.toList
    let labels ← fs.mapM fun (f : TSyntax `st_field) =>
      match f with
      | `(st_field| $l:ident : $_) => pure l
      | stx => throwErrorAt stx "unexpected field"
    checkDistinct "field label" labels
    return .record (← fs.mapM (elabField sc))
  | `(st_ty| { $x:ident : $c | $φ }) => do
    return .refine (identName x) (← elabStrSort sc c) (← elabFormula (sc.pushVar (identName x)) φ)
  | `(st_ty| ( $x:ident : $q ) => $τ) => do
    match ← elabSort sc q with
    | .idx q => return .ilam (identName x) q (← elabTy (sc.pushVar (identName x)) τ)
    | .prf φ => return .plam φ (← elabTy (sc.pushPrf (identName x)) τ)
  | `(st_ty| ( $X:ident :: $κ ) => $τ) => do
    return .tlam (identName X) (← elabKind sc κ) (← elabTy (sc.pushTy (identName X)) τ)
  | `(st_ty| $q:st_sort => $τ) => do
    match ← elabSort sc q with
    | .idx q => return .ilam anonName q (← elabTy (sc.pushVar anonName) τ)
    | .prf φ => return .plam φ (← elabTy sc τ)
  | `(st_ty| str) => pure (.refine anonName .str .true)
  | `(st_ty| str+) => pure (.refine anonName .strPlus .true)
  | `(st_ty| $s:str) => pure (.refine anonName (.lit s.getString) .true)
  | `(st_ty| $X:ident) => return .var (← sc.resolveTy X)
  | `(st_ty| $defs:st_typedef* in $τ) => elabLets sc defs.toList τ
  | `(st_ty| ( $τ $args* )) => do
    args.foldlM (init := ← elabTy sc τ) fun acc arg => do
      match arg with
      | `(st_arg| $e:st_atom) => return .iapp acc (← elabAtom sc e)
      | `(st_arg| ! $σ) => return .tapp acc (← elabTy sc σ)
      | stx => throwErrorAt stx "unexpected argument"
  | stx => throwErrorAt stx "unexpected type"

/-- A dictionary `{ [x₁ : c₁, …, xₙ : cₙ] φ₁, …, φₖ : τ }` of mode `m`: a chain of `n`
dictionaries (`mkDictChain`). -/
partial def elabDict (sc : Scope) (m : DictMode) (keys : List (TSyntax `st_key))
    (gs : List (TSyntax `st_formula)) (τ : TSyntax `st_ty) : CoreM Ty := do
  let keyNames := (← keys.mapM (elabKey sc)).map fun (x, c) => (identName x, c)
  let inner := keyNames.foldl (fun sc (x, _) => sc.pushVar x) sc
  let guards ← gs.mapM (elabFormula inner)
  let body ← elabTy inner τ
  return mkDictChain m keyNames guards body

partial def elabField (sc : Scope) : TSyntax `st_field → CoreM (String × Ty)
  | `(st_field| $l:ident : $τ) => return (identName l, ← elabTy sc τ)
  | stx => throwErrorAt stx "unexpected field"

/-- `type X₁ = τ₁ … type Xₙ = τₙ in σ`: each `Xᵢ` is in scope in the definitions after it. -/
partial def elabLets (sc : Scope) : List (TSyntax `st_typedef) → TSyntax `st_ty → CoreM Ty
  | [], σ => elabTy sc σ
  | d :: ds, σ => do
    match d with
    | `(st_typedef| type $X:ident = $τ) =>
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
