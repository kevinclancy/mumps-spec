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
  and dictionaries with several keys. Node types of the shapes of a record, a dictionary or a
  refinement are printed as such, and others with their root, fields and key families as entries.
  An optional field is printed as `ℓ? : τ`.
* A label that is not a simple identifier, such as `0`, is printed as a string literal.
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
`tuple`; otherwise each field but the last is followed by its delimiter. The name of an optional field
is followed by a question mark. A union with fewer than
two alternatives is printed with a leading `|`, so that it is not read as parentheses. A tuple whose
fields but the last are empty and anonymous is printed as the `tagged` sort that it stands for. -/
def ppStrSort : StrSort → String
  | .str => "str"
  | .strPlus => "str+"
  | .lit s => s.quote
  | .num pos => if pos then "pos" else "num"
  | .tuple x c rest =>
    match rest with
    | [] => s!"tuple \{ {x} : {ppStrSort c} }"
    | (d, _, _) :: _ =>
      let tag := if x == "_" && c == .lit "" then ppTagRest rest else none
      if let some (s, field) := tag then
        s!"tagged {(String.ofList s).quote} \{ {field} }"
      else if rest.all (·.1 == d) then
        s!"tuple {ppChar d} \{ {x} : {ppStrSort c}{ppTupleUniform rest} }"
      else s!"tuple \{ {x} : {ppStrSort c}{ppTupleFields rest} }"
  | .union alts =>
    let body := ppAlts alts
    match alts with
    | [] | [_] => s!"(| {body})"
    | _ => s!"({body})"
  | .numTuple x pos y c =>
    s!"tuple + \{ {x} : {if pos then "pos" else "num"}, {y} : {ppStrSort c} }"
  | .without c cs => s!"({ppStrSort c} without {", ".intercalate (cs.map ppChar)})"
  | .only c cs => s!"({ppStrSort c} from {", ".intercalate (cs.map ppChar)})"
/-- If all later fields of a tuple but the last are empty and anonymous, the delimiters before the
last field, which are the tag of a `tagged` sort, and that field. -/
def ppTagRest : List (Char × Bool × String × StrSort) → Option (List Char × String)
  | [] => none
  | [(d, o, y, e)] => if o then none else some ([d], s!"{y} : {ppStrSort e}")
  | (d, o, y, e) :: r =>
    if !o && y == "_" && e == .lit "" then (ppTagRest r).map fun (s, field) => (d :: s, field) else none
/-- The later fields of a tuple whose delimiters are all the same. -/
def ppTupleUniform : List (Char × Bool × String × StrSort) → String
  | [] => ""
  | (_, o, y, e) :: r => s!", {y}{if o then "?" else ""} : {ppStrSort e}{ppTupleUniform r}"
/-- The later fields of a tuple, each preceded by the delimiter that ends the field before it. -/
def ppTupleFields : List (Char × Bool × String × StrSort) → String
  | [] => ""
  | (d, o, y, e) :: r => s!" : {ppChar d}, {y}{if o then "?" else ""} : {ppStrSort e}{ppTupleFields r}"
/-- The alternatives of a union, separated by `|`. -/
def ppAlts : List StrSort → String
  | [] => ""
  | [a] => ppStrSort a
  | a :: r => s!"{ppStrSort a} | {ppAlts r}"
end

/-- A variable in scope, for printing: its name, and its sort if it is a string, from which the names
of its fields are read. -/
structure Var where
  name : String
  sort : Option StrSort := none

/-- The names of the variables in scope. -/
def varNames (vs : List Var) : List String := vs.map Var.name

/-- The field `x.ℓ` of an atom that is printed as `x` and has the sort `c`, and the sort of the
field. A field without a name, which the concrete syntax cannot write, is printed by its position. -/
def ppProj (x : String) (c : Option StrSort) (s : Slot) : String × Option StrSort :=
  let name := match (c.map (·.slots)).getD [] |>.find? (fun s' => s'.2 == s) with
    | some (l, _) => l
    | none =>
      match s with
      | .piece before _ => s!"#{before.length}"
      | .num => "#num"
      | .rest => "#rest"
  (s!"{x}.{name}", c.bind (·.proj s))

/-- An atom, with its sort if it is known to be a string. A declared predicate whose name is also
the name of a variable in scope is marked with `✝`; the printer renames its own binders away from
the declared predicates, so this happens only when printing in a context that the schema author
wrote. -/
def ppAtomSort (G : List String) (names : List Var) : Atom → String × Option StrSort
  | .var i =>
    match names[i]? with
    | some v => (v.name, v.sort)
    | none => (s!"#{i}", none)
  | .glob i =>
    let x := G.getD i s!"#g{i}"
    (if x ∈ varNames names then x ++ "✝" else x, none)
  | .lit s => (s.quote, some (.lit s))
  | .proj e s =>
    let (x, c) := ppAtomSort G names e
    ppProj x c s

def ppAtom (G : List String) (names : List Var) (e : Atom) : String := (ppAtomSort G names e).1

def ppPredApp (G : List String) (names : List Var) (α : PredApp) : String :=
  s!"{ppAtom G names α.head}({", ".intercalate (α.args.map (ppAtom G names))})"

def ppFormula (G : List String) (names : List Var) : Formula → String
  | .true => "true"
  | .app α => ppPredApp G names α

/-- Choose display names for a list of binders that are all added to the same scope. -/
def freshNames (names : List String) : List String → List String
  | [] => []
  | x :: xs =>
    let x' := freshName names x
    x' :: freshNames (x' :: names) xs

def ppSig (G : List String) (names : List Var) (S : PredSig) : String :=
  let fs := freshNames (varNames names ++ G) (S.formals.map Prod.fst)
  let vars := fs.zipWith (fun x (_, c) => (⟨x, some c⟩ : Var)) S.formals
  let formals := ", ".intercalate <|
    (fs.zip S.formals).map fun (x, (_, c)) => s!"{x} : {ppStrSort c}"
  -- the first formal is variable 0
  let reqs := ", ".intercalate (S.reqs.map (ppPredApp G (vars ++ names)))
  let sig := if S.reqs.isEmpty then s!"({formals})" else s!"({formals} | {reqs})"
  let side (is : List Nat) := ", ".intercalate (is.map fun i => fs.getD i s!"#{i}")
  let fds := "; ".intercalate (S.fds.map fun fd => s!"{side fd.lhs} -> {side fd.rhs}")
  if S.fds.isEmpty then sig else s!"{sig} where {fds}"

def ppIdxSort (G : List String) (names : List Var) : IdxSort → String
  | .str c => ppStrSort c
  | .pred S => s!"pred {ppSig G names S}"

/-- A variable of the sort `q`. -/
def Var.ofSort (x : String) : IdxSort → Var
  | .str c => ⟨x, some c⟩
  | .pred _ => ⟨x, none⟩

/-- Whether a kind can be printed as the left operand of `->` without parentheses. -/
def Kind.isAtomic : Kind → Bool
  | .star | .starPlus => true
  | _ => false

def ppKind (G : List String) (names : List Var) : Kind → String
  | .star => "*"
  | .starPlus => "**"
  | .arrow κ ρ =>
    let l := ppKind G names κ
    let l := if Kind.isAtomic κ then l else s!"({l})"
    s!"{l} -> {ppKind G names ρ}"
  | .all x q κ =>
    let x' := freshName (varNames names ++ G) x
    let dom := if x' == "_" then ppIdxSort G names q else s!"({x'} : {ppIdxSort G names q})"
    s!"{dom} -> {ppKind G (.ofSort x' q :: names) κ}"
  | .imp φ κ => s!"prf {ppFormula G names φ} -> {ppKind G names κ}"

/-- The words that cannot be the label of a field unquoted, because they are keywords of Lean or
of the surface language. -/
def reservedLabels : List String :=
  ["at", "by", "def", "do", "else", "end", "fun", "have", "if", "in", "let", "match", "prefix",
    "infix", "notation", "open", "pred", "prf", "show", "sort", "str", "then", "true", "tuple", "tagged",
    "type", "where", "with", "without", "predicates", "theorem", "import", "namespace", "section",
    "variable", "structure", "inductive", "instance", "class", "deriving", "mutual", "partial",
    "private", "protected", "universe", "from", "fun", "return", "for", "unless", "try", "catch",
    "finally", "set_option", "local", "scoped", "attribute", "example", "abbrev", "opaque",
    "axiom", "macro", "syntax", "elab", "this", "Type", "Prop", "Sort", "forall", "exists"]

/-- A label of a field: unquoted if it is a simple identifier, and otherwise a string literal, as
in `"0" : τ`. -/
def ppLabel (l : String) : String :=
  let simple := match l.toList with
    | c :: cs => (c.isAlpha || c == '_') && cs.all (fun c => c.isAlphanum || c == '_')
    | [] => false
  if simple && !reservedLabels.contains l then l else l.quote

/-- The label of an optional field, `ℓ?` or `"0"?`. -/
def ppOptLabel (l : String) : String := ppLabel l ++ "?"

/-- The head of a branch of a `case`, `| c x =>`, or `| c =>` if `x` is anonymous. -/
def ppBranchHead (x : String) (c : StrSort) : String :=
  if x == "_" then s!" | {ppStrSort c} => " else s!" | {ppStrSort c} {x} => "

mutual
/-- A clause of a refinement. A `case` extends as far to the right as possible, so it is
parenthesized unless it is the `last` thing in the refinement. -/
def ppClause (G : List String) (names : List Var) (last : Bool) : Clause → String
  | .holds φ => ppFormula G names φ
  | .cases e bs =>
    let body := s!"case {ppAtom G names e} of{ppBranches G names bs}"
    if last then body else s!"({body})"
/-- Clauses separated by commas; `true` for none. `last` says whether they end the refinement. -/
def ppClauses (G : List String) (names : List Var) (last : Bool) : List Clause → String
  | [] => "true"
  | [ψ] => ppClause G names last ψ
  | ψ :: ψs => s!"{ppClause G names false ψ}, {ppClauses G names last ψs}"
def ppBranches (G : List String) (names : List Var) : List (Branch Clause) → String
  | [] => ""
  | ⟨x, c, ψs⟩ :: bs =>
    let x' := freshName (varNames names ++ G) x
    ppBranchHead x' c ++ ppClauses G (⟨x', some c⟩ :: names) false ψs ++ ppBranches G names bs
end

/-- A string refinement `{x : c | ψ₁, …, ψₖ}`, printed as `c` when `x` is anonymous and there are no
clauses. The concrete syntax needs a clause after a named variable, so `true` is printed for
none. -/
def ppRefine (G : List String) (names : List Var) (x : String) (c : StrSort)
    (ψs : List Clause) : String :=
  match x, ψs with
  | "_", [] => ppStrSort c
  | _, _ =>
    let x' := freshName (varNames names ++ G) x
    s!"\{ {x'} : {ppStrSort c} | {ppClauses G (⟨x', some c⟩ :: names) true ψs} }"

mutual

/-- Print a type. `names` are the index variables in scope and `tnames` the type variables. -/
partial def ppTy (G : List String) (names : List Var) (tnames : List String) : Ty → String
  | .var X => tnames[X]?.getD s!"#{X}"
  | .refine x c φ => ppRefine G names x c φ
  | .dict x c m gs τ => s!"\{ {ppFam G names tnames [] x c m gs τ} }"
  | .node r fs Fs =>
    let root := match r with
      | some ⟨x, c, φ, req⟩ => [s!"{if req then "@" else "@?"} : {ppRefine G names x c φ}"]
      | none => []
    let fams := Fs.map fun ⟨x, c, m, gs, τ⟩ => ppFam G names tnames [] x c m gs τ
    let entries := root ++ ppFields G names tnames fs ++ fams
    if entries.isEmpty then "{ }" else s!"\{ {", ".intercalate entries} }"
  | .ilam x q τ =>
    let x' := freshName (varNames names ++ G) x
    let dom := if x' == "_" then ppIdxSort G names q else s!"({x'} : {ppIdxSort G names q})"
    s!"{dom} => {ppTy G (.ofSort x' q :: names) tnames τ}"
  | .plam φ τ => s!"prf {ppFormula G names φ} => {ppTy G names tnames τ}"
  | .tlam X κ τ =>
    let X' := freshName tnames X
    s!"({X'} :: {ppKind G names κ}) => {ppTy G names (X' :: tnames) τ}"
  | .tapp τ σ => s!"({ppApp G names tnames τ} !{ppTyArg G names tnames σ})"
  | .iapp τ e => s!"({ppApp G names tnames τ} {ppAtom G names e})"
  | .tlet X τ σ => s!"type {X} = {ppTy G names tnames τ} {ppLet G names tnames X σ}"

/-- A type in argument position: parenthesized unless it is atomic. -/
partial def ppTyArg (G : List String) (names : List Var) (tnames : List String) : Ty → String
  | .var X => ppTy G names tnames (.var X)
  | .node r fs Fs => ppTy G names tnames (.node r fs Fs)
  | .tapp τ σ => ppTy G names tnames (.tapp τ σ)
  | .iapp τ e => ppTy G names tnames (.iapp τ e)
  | τ => s!"({ppTy G names tnames τ})"

/-- The head and arguments of an application, without the enclosing parentheses. -/
partial def ppApp (G : List String) (names : List Var) (tnames : List String) : Ty → String
  | .tapp τ σ => s!"{ppApp G names tnames τ} !{ppTyArg G names tnames σ}"
  | .iapp τ e => s!"{ppApp G names tnames τ} {ppAtom G names e}"
  | τ => ppTyArg G names tnames τ

/-- A key family `[x : c] gs : τ`, without braces, merging a chain of dictionaries of the same
mode, all but the last without guards, into one family with several keys. `keys` are the keys
printed so far, outermost first; `names` already contains them.

A subset family is printed with `in`, or with no guards at all if it has none. A total family
without guards, which the concrete syntax cannot express directly (no guards means a subset
family), is printed with the guard `true`, which has the same meaning.

An optional field is printed as `ℓ? : τ`, and never merged into a chain. -/
partial def ppFam (G : List String) (names : List Var) (tnames keys : List String) (x : String)
    (c : StrSort) (m : DictMode) (gs : List Formula) : Ty → String
  | τ =>
    if let some l := Family.optLabel? ⟨x, c, m, gs, τ⟩ then
      s!"{ppOptLabel l} : {ppTy G (⟨"_", some c⟩ :: names) tnames τ}"
    else
    let x' := freshName (varNames names ++ G) x
    let keys := keys ++ [s!"{x'} : {ppStrSort c}"]
    let names := ⟨x', some c⟩ :: names
    match gs, τ with
    | [], .dict y d m' hs body =>
      if m' == m && (Family.optLabel? ⟨y, d, m', hs, body⟩).isNone then
        ppFam G names tnames keys y d m hs body
      else finish names keys gs τ
    | _, _ => finish names keys gs τ
where
  finish (names : List Var) (keys : List String) (gs : List Formula) (τ : Ty) : String :=
    let guards := ", ".intercalate (gs.map (ppFormula G names))
    let guards := match m, gs with
      | .subset, [] => ""
      | .subset, _ => " in " ++ guards
      | .total, [] => " true"
      | .total, _ => " " ++ guards
    s!"[{", ".intercalate keys}]{guards} : {ppTy G names tnames τ}"

/-- The fields of a node type, `ℓ : τ`. -/
partial def ppFields (G : List String) (names : List Var) (tnames : List String) : List (String × Ty) → List String
  | [] => []
  | (l, τ) :: fs => s!"{ppLabel l} : {ppTy G names tnames τ}" :: ppFields G names tnames fs

/-- The rest of a sequence of type definitions. -/
partial def ppLet (G : List String) (names : List Var) (tnames : List String) (X : String) : Ty → String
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
