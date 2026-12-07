import SchemaTypes.Surface.Context

/-!
# Pretty printing

Prints de Bruijn terms in the concrete syntax of the surface language, using the name hints that
the binders carry. The printer takes the names of the variables in scope, innermost first.

* A binder whose name hint clashes with a name already in scope is renamed by adding primes, so
  that the output never misattributes a variable.
* In a context (`displayNames`), the innermost variable keeps its name, and outer variables that
  it shadows are marked with `✝`, following Lean's convention for inaccessible names.
* The derived forms of the concrete syntax are recovered where possible: `str` and `"s"` as types,
  and dictionaries with several keys.
* A schema is printed with its `predicates` block (`ppSchema`).
-/

namespace SchemaTypes.Surface.Pretty

/-- Rename `x` by adding primes until it does not occur in `avoid`. The anonymous name `_` is never
renamed. -/
def freshName (avoid : List String) (x : String) : String :=
  if x == "_" then x else go (avoid.length + 1) x
where
  go : Nat → String → String
    | 0, y => y
    | n + 1, y => if y ∈ avoid then go n (y ++ "'") else y

/-- Display names for the variables of a context, innermost first: a name shadowed by an inner
variable is marked with `✝`. -/
def displayNames (names : List String) : List String :=
  (go names.reverse []).reverse
where
  /-- Process from the outermost variable inwards; `inner` are the remaining (inner) names. -/
  go : List String → List String → List String
    | [], acc => acc
    | x :: inner, acc =>
      let x' := if x != "_" && x ∈ inner then mark inner.length x inner else x
      go inner (acc ++ [x'])
  mark : Nat → String → List String → String
    | 0, y, _ => y
    | n + 1, y, inner => if y ∈ inner then mark n (y ++ "✝") inner else y

def ppStrSort : StrSort → String
  | .str => "str"
  | .strPlus => "str+"
  | .lit s => s.quote

def ppAtom (names : List String) : Atom → String
  | .var i => names[i]?.getD s!"#{i}"
  | .lit s => s.quote

def ppPredApp (names : List String) (α : PredApp) : String :=
  s!"{ppAtom names α.head}({", ".intercalate (α.args.map (ppAtom names))})"

def ppFormula (names : List String) : Formula → String
  | .true => "true"
  | .app α => ppPredApp names α

/-- Choose display names for a list of binders that are all added to the same scope. -/
def freshNames (names : List String) : List String → List String
  | [] => []
  | x :: xs =>
    let x' := freshName names x
    x' :: freshNames (x' :: names) xs

def ppSig (names : List String) (S : PredSig) : String :=
  let fs := freshNames names (S.formals.map Prod.fst)
  let formals := ", ".intercalate <|
    (fs.zip S.formals).map fun (x, (_, c)) => s!"{x} : {ppStrSort c}"
  -- the first formal is variable 0
  let reqs := ", ".intercalate (S.reqs.map (ppPredApp (fs ++ names)))
  if S.reqs.isEmpty then s!"({formals})" else s!"({formals} | {reqs})"

def ppIdxSort (names : List String) : IdxSort → String
  | .str c => ppStrSort c
  | .pred S => s!"pred {ppSig names S}"

/-- Whether a kind can be printed as the left operand of `->` without parentheses. -/
def Kind.isAtomic : Kind → Bool
  | .star | .starPlus => true
  | _ => false

def ppKind (names : List String) : Kind → String
  | .star => "*"
  | .starPlus => "**"
  | .arrow κ ρ =>
    let l := ppKind names κ
    let l := if Kind.isAtomic κ then l else s!"({l})"
    s!"{l} -> {ppKind names ρ}"
  | .all x q κ =>
    let x' := freshName names x
    let dom := if x' == "_" then ppIdxSort names q else s!"({x'} : {ppIdxSort names q})"
    s!"{dom} -> {ppKind (x' :: names) κ}"
  | .imp φ κ => s!"prf {ppFormula names φ} -> {ppKind names κ}"

mutual

/-- Print a type. `names` are the index variables in scope and `tnames` the type variables. -/
partial def ppTy (names tnames : List String) : Ty → String
  | .var X => tnames[X]?.getD s!"#{X}"
  | .dict x c m gs τ => ppDict names tnames [] x c m gs τ
  | .record fs => s!"\{ {ppFields names tnames fs} }"
  | .refine x c φ =>
    match x, φ with
    | "_", .true => ppStrSort c
    | _, _ =>
      let x' := freshName names x
      s!"\{ {x'} : {ppStrSort c} | {ppFormula (x' :: names) φ} }"
  | .ilam x q τ =>
    let x' := freshName names x
    let dom := if x' == "_" then ppIdxSort names q else s!"({x'} : {ppIdxSort names q})"
    s!"{dom} => {ppTy (x' :: names) tnames τ}"
  | .plam φ τ => s!"prf {ppFormula names φ} => {ppTy names tnames τ}"
  | .tlam X κ τ =>
    let X' := freshName tnames X
    s!"({X'} :: {ppKind names κ}) => {ppTy names (X' :: tnames) τ}"
  | .tapp τ σ => s!"({ppApp names tnames τ} !{ppTyArg names tnames σ})"
  | .iapp τ e => s!"({ppApp names tnames τ} {ppAtom names e})"
  | .tlet X τ σ => s!"type {X} = {ppTy names tnames τ} {ppLet names tnames X σ}"

/-- A type in argument position: parenthesized unless it is atomic. -/
partial def ppTyArg (names tnames : List String) : Ty → String
  | .var X => ppTy names tnames (.var X)
  | .record fs => ppTy names tnames (.record fs)
  | .dict x c m gs τ => ppTy names tnames (.dict x c m gs τ)
  | .refine x c φ => ppTy names tnames (.refine x c φ)
  | .tapp τ σ => ppTy names tnames (.tapp τ σ)
  | .iapp τ e => ppTy names tnames (.iapp τ e)
  | τ => s!"({ppTy names tnames τ})"

/-- The head and arguments of an application, without the enclosing parentheses. -/
partial def ppApp (names tnames : List String) : Ty → String
  | .tapp τ σ => s!"{ppApp names tnames τ} !{ppTyArg names tnames σ}"
  | .iapp τ e => s!"{ppApp names tnames τ} {ppAtom names e}"
  | τ => ppTyArg names tnames τ

/-- A dictionary, merging a chain of dictionaries of the same mode, all but the last without
guards, into one dictionary with several keys. `keys` are the keys printed so far, outermost
first; `names` already contains them.

A subset dictionary is printed with `in`, or with no guards at all if it has none. A total
dictionary without guards, which the concrete syntax cannot express directly (no guards means a
subset dictionary), is printed with the guard `true`, which has the same meaning. -/
partial def ppDict (names tnames : List String) (keys : List String) (x : String) (c : StrSort)
    (m : DictMode) (gs : List Formula) : Ty → String
  | τ =>
    let x' := freshName names x
    let keys := keys ++ [s!"{x'} : {ppStrSort c}"]
    let names := x' :: names
    match gs, τ with
    | [], .dict y d m' hs body =>
      if m' == m then ppDict names tnames keys y d m hs body
      else finish names keys gs τ
    | _, _ => finish names keys gs τ
where
  finish (names keys : List String) (gs : List Formula) (τ : Ty) : String :=
    let guards := ", ".intercalate (gs.map (ppFormula names))
    let guards := match m, gs with
      | .subset, [] => ""
      | .subset, _ => " in " ++ guards
      | .total, [] => " true"
      | .total, _ => " " ++ guards
    s!"\{ [{", ".intercalate keys}]{guards} : {ppTy names tnames τ} }"

partial def ppFields (names tnames : List String) : List (String × Ty) → String
  | [] => ""
  | [(l, τ)] => s!"{l} : {ppTy names tnames τ}"
  | (l, τ) :: fs => s!"{l} : {ppTy names tnames τ}, {ppFields names tnames fs}"

/-- The rest of a sequence of type definitions. -/
partial def ppLet (names tnames : List String) (X : String) : Ty → String
  | .tlet Y τ σ =>
    let tnames := X :: tnames
    s!"type {Y} = {ppTy names tnames τ} {ppLet names tnames Y σ}"
  | σ => s!"in {ppTy names (X :: tnames) σ}"

end

/-- Print a closed type. -/
def ppClosedTy (τ : Ty) : String := ppTy [] [] τ

/-- Print a schema: its `predicates` block, if it declares predicates, then its body. -/
def ppSchema (S : Schema) : String :=
  let (names, decls) := S.preds.foldl (init := ([], "")) fun (names, acc) (P, Sg) =>
    let P' := freshName names P
    (P' :: names, acc ++ s!" {P'}{ppSig names Sg}")
  if S.preds.isEmpty then ppTy [] [] S.body
  else s!"predicates{decls} end {ppTy names [] S.body}"

end SchemaTypes.Surface.Pretty

namespace SchemaTypes.Surface

instance : ToString Kind := ⟨Pretty.ppKind []⟩
instance : ToString Ty := ⟨Pretty.ppClosedTy⟩
instance : ToString Schema := ⟨Pretty.ppSchema⟩

end SchemaTypes.Surface
