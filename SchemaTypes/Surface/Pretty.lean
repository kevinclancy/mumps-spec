import SchemaTypes.Surface.Context

/-!
# Pretty printing

Prints de Bruijn terms in the concrete syntax of the surface language, using the name hints that
the binders carry. The printer takes the names `G` of the declared predicates, in declaration
order, and the names of the variables in scope, innermost first.

* A binder whose name hint clashes with a name already in scope, or with a declared predicate, is
  renamed by adding primes, so that the output never misattributes a variable.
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

/-- A character literal, as Lean writes it. -/
def ppChar (c : Char) : String := c.quote

mutual
/-- A string sort. A tuple whose delimiters are all the same is printed with one delimiter after
`tuple`; otherwise each field but the last is followed by its delimiter. A union with fewer than
two alternatives is printed with a leading `|`, so that it is not read as parentheses. -/
def ppStrSort : StrSort → String
  | .str => "str"
  | .strPlus => "str+"
  | .lit s => s.quote
  | .tuple x c rest =>
    match rest with
    | [] => s!"tuple \{ {x} : {ppStrSort c} }"
    | (d, _, _) :: _ =>
      if rest.all (·.1 == d) then
        s!"tuple {ppChar d} \{ {x} : {ppStrSort c}{ppTupleUniform rest} }"
      else s!"tuple \{ {x} : {ppStrSort c}{ppTupleFields rest} }"
  | .union alts =>
    let body := ppAlts alts
    match alts with
    | [] | [_] => s!"(| {body})"
    | _ => s!"({body})"
  | .without c cs => s!"({ppStrSort c} without {", ".intercalate (cs.map ppChar)})"
/-- The later fields of a tuple whose delimiters are all the same. -/
def ppTupleUniform : List (Char × String × StrSort) → String
  | [] => ""
  | (_, y, e) :: r => s!", {y} : {ppStrSort e}{ppTupleUniform r}"
/-- The later fields of a tuple, each preceded by the delimiter that ends the field before it. -/
def ppTupleFields : List (Char × String × StrSort) → String
  | [] => ""
  | (d, y, e) :: r => s!" : {ppChar d}, {y} : {ppStrSort e}{ppTupleFields r}"
/-- The alternatives of a union, separated by `|`. -/
def ppAlts : List StrSort → String
  | [] => ""
  | [a] => ppStrSort a
  | a :: r => s!"{ppStrSort a} | {ppAlts r}"
end

/-- An atom. A declared predicate whose name is also the name of a variable in scope is marked
with `✝`; the printer renames its own binders away from the declared predicates, so this happens
only when printing in a context that the schema author wrote. -/
def ppAtom (G names : List String) : Atom → String
  | .var i => names[i]?.getD s!"#{i}"
  | .glob i =>
    let x := G.getD i s!"#g{i}"
    if x ∈ names then x ++ "✝" else x
  | .lit s => s.quote

def ppPredApp (G names : List String) (α : PredApp) : String :=
  s!"{ppAtom G names α.head}({", ".intercalate (α.args.map (ppAtom G names))})"

def ppFormula (G names : List String) : Formula → String
  | .true => "true"
  | .app α => ppPredApp G names α

/-- Choose display names for a list of binders that are all added to the same scope. -/
def freshNames (names : List String) : List String → List String
  | [] => []
  | x :: xs =>
    let x' := freshName names x
    x' :: freshNames (x' :: names) xs

def ppSig (G names : List String) (S : PredSig) : String :=
  let fs := freshNames (names ++ G) (S.formals.map Prod.fst)
  let formals := ", ".intercalate <|
    (fs.zip S.formals).map fun (x, (_, c)) => s!"{x} : {ppStrSort c}"
  -- the first formal is variable 0
  let reqs := ", ".intercalate (S.reqs.map (ppPredApp G (fs ++ names)))
  let sig := if S.reqs.isEmpty then s!"({formals})" else s!"({formals} | {reqs})"
  let side (is : List Nat) := ", ".intercalate (is.map fun i => fs.getD i s!"#{i}")
  let fds := "; ".intercalate (S.fds.map fun fd => s!"{side fd.lhs} -> {side fd.rhs}")
  if S.fds.isEmpty then sig else s!"{sig} where {fds}"

def ppIdxSort (G names : List String) : IdxSort → String
  | .str c => ppStrSort c
  | .pred S => s!"pred {ppSig G names S}"

/-- Whether a kind can be printed as the left operand of `->` without parentheses. -/
def Kind.isAtomic : Kind → Bool
  | .star | .starPlus => true
  | _ => false

def ppKind (G names : List String) : Kind → String
  | .star => "*"
  | .starPlus => "**"
  | .arrow κ ρ =>
    let l := ppKind G names κ
    let l := if Kind.isAtomic κ then l else s!"({l})"
    s!"{l} -> {ppKind G names ρ}"
  | .all x q κ =>
    let x' := freshName (names ++ G) x
    let dom := if x' == "_" then ppIdxSort G names q else s!"({x'} : {ppIdxSort G names q})"
    s!"{dom} -> {ppKind G (x' :: names) κ}"
  | .imp φ κ => s!"prf {ppFormula G names φ} -> {ppKind G names κ}"

mutual

/-- Print a type. `names` are the index variables in scope and `tnames` the type variables. -/
partial def ppTy (G names tnames : List String) : Ty → String
  | .var X => tnames[X]?.getD s!"#{X}"
  | .dict x c m gs τ => ppDict G names tnames [] x c m gs τ
  | .record fs => s!"\{ {ppFields G names tnames fs} }"
  | .refine x c φ =>
    match x, φ with
    | "_", .true => ppStrSort c
    | _, _ =>
      let x' := freshName (names ++ G) x
      s!"\{ {x'} : {ppStrSort c} | {ppFormula G (x' :: names) φ} }"
  | .ilam x q τ =>
    let x' := freshName (names ++ G) x
    let dom := if x' == "_" then ppIdxSort G names q else s!"({x'} : {ppIdxSort G names q})"
    s!"{dom} => {ppTy G (x' :: names) tnames τ}"
  | .plam φ τ => s!"prf {ppFormula G names φ} => {ppTy G names tnames τ}"
  | .tlam X κ τ =>
    let X' := freshName tnames X
    s!"({X'} :: {ppKind G names κ}) => {ppTy G names (X' :: tnames) τ}"
  | .tapp τ σ => s!"({ppApp G names tnames τ} !{ppTyArg G names tnames σ})"
  | .iapp τ e => s!"({ppApp G names tnames τ} {ppAtom G names e})"
  | .tlet X τ σ => s!"type {X} = {ppTy G names tnames τ} {ppLet G names tnames X σ}"

/-- A type in argument position: parenthesized unless it is atomic. -/
partial def ppTyArg (G names tnames : List String) : Ty → String
  | .var X => ppTy G names tnames (.var X)
  | .record fs => ppTy G names tnames (.record fs)
  | .dict x c m gs τ => ppTy G names tnames (.dict x c m gs τ)
  | .refine x c φ => ppTy G names tnames (.refine x c φ)
  | .tapp τ σ => ppTy G names tnames (.tapp τ σ)
  | .iapp τ e => ppTy G names tnames (.iapp τ e)
  | τ => s!"({ppTy G names tnames τ})"

/-- The head and arguments of an application, without the enclosing parentheses. -/
partial def ppApp (G names tnames : List String) : Ty → String
  | .tapp τ σ => s!"{ppApp G names tnames τ} !{ppTyArg G names tnames σ}"
  | .iapp τ e => s!"{ppApp G names tnames τ} {ppAtom G names e}"
  | τ => ppTyArg G names tnames τ

/-- A dictionary, merging a chain of dictionaries of the same mode, all but the last without
guards, into one dictionary with several keys. `keys` are the keys printed so far, outermost
first; `names` already contains them.

A subset dictionary is printed with `in`, or with no guards at all if it has none. A total
dictionary without guards, which the concrete syntax cannot express directly (no guards means a
subset dictionary), is printed with the guard `true`, which has the same meaning. -/
partial def ppDict (G names tnames : List String) (keys : List String) (x : String) (c : StrSort)
    (m : DictMode) (gs : List Formula) : Ty → String
  | τ =>
    let x' := freshName (names ++ G) x
    let keys := keys ++ [s!"{x'} : {ppStrSort c}"]
    let names := x' :: names
    match gs, τ with
    | [], .dict y d m' hs body =>
      if m' == m then ppDict G names tnames keys y d m hs body
      else finish names keys gs τ
    | _, _ => finish names keys gs τ
where
  finish (names keys : List String) (gs : List Formula) (τ : Ty) : String :=
    let guards := ", ".intercalate (gs.map (ppFormula G names))
    let guards := match m, gs with
      | .subset, [] => ""
      | .subset, _ => " in " ++ guards
      | .total, [] => " true"
      | .total, _ => " " ++ guards
    s!"\{ [{", ".intercalate keys}]{guards} : {ppTy G names tnames τ} }"

partial def ppFields (G names tnames : List String) : List (String × Ty) → String
  | [] => ""
  | [(l, τ)] => s!"{l} : {ppTy G names tnames τ}"
  | (l, τ) :: fs => s!"{l} : {ppTy G names tnames τ}, {ppFields G names tnames fs}"

/-- The rest of a sequence of type definitions. -/
partial def ppLet (G names tnames : List String) (X : String) : Ty → String
  | .tlet Y τ σ =>
    let tnames := X :: tnames
    s!"type {Y} = {ppTy G names tnames τ} {ppLet G names tnames Y σ}"
  | σ => s!"in {ppTy G names (X :: tnames) σ}"

end

/-- Print a closed type. -/
def ppClosedTy (τ : Ty) : String := ppTy [] [] [] τ

/-- Print a schema: its `predicates` block, if it declares predicates, then its body. -/
def ppSchema (S : Schema) : String :=
  let G := S.preds.map Prod.fst
  let decls := (S.preds.zipIdx.map fun ((P, Sg), i) => s!" {P}{ppSig (G.take i) [] Sg}").foldl
    (· ++ ·) ""
  if S.preds.isEmpty then ppTy G [] [] S.body
  else s!"predicates{decls} end {ppTy G [] [] S.body}"

end SchemaTypes.Surface.Pretty

namespace SchemaTypes.Surface

instance : ToString Kind := ⟨Pretty.ppKind [] []⟩
instance : ToString Ty := ⟨Pretty.ppClosedTy⟩
instance : ToString Schema := ⟨Pretty.ppSchema⟩

end SchemaTypes.Surface
