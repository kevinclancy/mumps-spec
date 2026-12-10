import SchemaTypes.Surface.Judgments
import SchemaTypes.Surface.Pretty

/-!
# The kind checker

An executable kind checker for the surface language. `kindOf Δ Ω Γ τ` synthesizes the kind of
`τ`, or fails with a message explaining why `τ` has no kind.

The judgments of `SchemaTypes.Surface.Judgments` are propositions. Wherever a rule has a premise
such as `κ ≤ *` or `Ω ⊩ φ`, the checker evaluates a function that computes the answer (for example
`Kind.le : Kind → Kind → Bool`). `SchemaTypes.Surface.Correctness` proves that each of these
functions agrees with the corresponding proposition, and that `kindOf` agrees with `HasKind`.

All functions here are defined by structural recursion, so that the kernel can evaluate them.
This is what allows `decide`-style proofs that a particular schema is well kinded.
-/

namespace SchemaTypes.Surface

open Pretty

/-- Fail with `msg` unless `b` holds. -/
@[inline] def ensure (b : Bool) (msg : String) : Except String Unit :=
  if b then pure () else throw msg

/-- Prefix the error message of a failed check with a description of where the check happened. -/
@[inline] def within (loc : String) (x : Except String α) : Except String α :=
  x.mapError fun msg => s!"{loc}: {msg}"

/-! ## Subsorting and subkinding -/

/-- Decides `c ≤ d` by trying every rule whose conclusion fits, with at most `n` nested rule
applications. The rules recurse into either sort or into both, so the recursion is on the bound;
`StrSort.le` starts it with the combined size of the two sorts, which every derivation fits in. -/
def StrSort.leN : Nat → StrSort → StrSort → Bool
  | 0, _, _ => false
  | n + 1, c, d =>
    -- the rules for the shape of `d`: `C-Str`, `C-StrPlus`, `C-UnionR`, `C-WithoutR`
    (match d with
     | .str => true
     | .strPlus => c.nonempty
     | .union alts => alts.any (StrSort.leN n c)
     | .without d' cs => StrSort.leN n c d' && cs.all (fun ch => !c.chars ch)
     | _ => false) ||
    -- the rules for the shape of `c`: `C-UnionL`, `C-WithoutL`
    (match c with
     | .union alts => alts.all (fun a => StrSort.leN n a d)
     | .without c' _ => StrSort.leN n c' d
     | _ => false) ||
    -- the rules for both: `C-Lit`, `C-Field`, `C-Tuple`
    (match c, d with
     | .lit s, .lit t => decide (s = t)
     | .tuple _ c₀ [], .tuple _ d₀ [] => StrSort.leN n c₀ d₀
     | .tuple _ c₀ ((δ, y, c₁) :: r), .tuple _ d₀ ((δ', y', d₁) :: r') =>
       decide (δ = δ') && StrSort.leN n c₀ d₀ && StrSort.leN n (.tuple y c₁ r) (.tuple y' d₁ r')
     | _, _ => false)

/-- Decides `c ≤ d`. -/
def StrSort.le (c d : StrSort) : Bool := StrSort.leN (c.size + d.size) c d

/-! ## String sort formation -/

mutual
/-- Decides `⊢ c strsort`. -/
def StrSort.wf : StrSort → Bool
  | .str | .strPlus | .lit _ => true
  | .tuple _ c rest => c.wf && StrSort.wfRest c rest
  | .union alts => StrSort.wfAll alts && StrSort.allDisjoint alts
  | .without c _ => c.wf
/-- `wf`, for the fields of a tuple after the field `c`. -/
def StrSort.wfRest : StrSort → List (Char × String × StrSort) → Bool
  | _, [] => true
  | c, (δ, _, e) :: r => !c.chars δ && e.wf && StrSort.wfRest e r
/-- `wf`, for the alternatives of a union. -/
def StrSort.wfAll : List StrSort → Bool
  | [] => true
  | a :: r => a.wf && StrSort.wfAll r
end

/-- Why two discriminators are not disjoint. -/
def Disc.overlap : Disc → Disc → String
  | .exact s, .exact _ => s!"both are the string {(String.ofList s).quote}"
  | .exact s, .startsWith p | .startsWith p, .exact s =>
    s!"the string {(String.ofList s).quote} begins with the prefix {(String.ofList p).quote}"
  | .startsWith p, .startsWith q =>
    s!"the prefixes {(String.ofList p).quote} and {(String.ofList q).quote} overlap"

mutual
/-- A reason why a sort is not well formed, if it is not. Only used in error messages. -/
def StrSort.wfProblem : StrSort → Option String
  | .str | .strPlus | .lit _ => none
  | .tuple x c rest => c.wfProblem <|> StrSort.wfProblemRest x c rest
  | .union alts => StrSort.wfProblemAll alts <|> StrSort.disjointProblem alts
  | .without c _ => c.wfProblem
def StrSort.wfProblemRest : String → StrSort → List (Char × String × StrSort) → Option String
  | _, _, [] => none
  | x, c, (δ, y, e) :: r =>
    if c.chars δ then
      some s!"the field {x} of sort {Pretty.ppStrSort c} may contain its delimiter \
        {Pretty.ppChar δ}, so a tuple cannot be split into its fields"
    else e.wfProblem <|> StrSort.wfProblemRest y e r
def StrSort.wfProblemAll : List StrSort → Option String
  | [] => none
  | a :: r => a.wfProblem <|> StrSort.wfProblemAll r
/-- The first two alternatives of a union whose discriminators are not disjoint. -/
def StrSort.disjointProblem : List StrSort → Option String
  | [] => none
  | a :: r =>
    match r.find? (fun b => !a.disc.disjoint b.disc) with
    | some b =>
      some s!"the alternatives {Pretty.ppStrSort a} and {Pretty.ppStrSort b} of a union may \
        admit the same string ({a.disc.overlap b.disc}), so a union is not discriminated by \
        prefixes"
    | none => StrSort.disjointProblem r
end

/-- Decides `⊢ c strsort`, explaining a failure. -/
def checkStrSort (c : StrSort) : Except String Unit :=
  ensure c.wf s!"the string sort {Pretty.ppStrSort c} is not well formed: \
    {c.wfProblem.getD "(no reason found)"}"

/-- Decides `q ≤ q'`. -/
def IdxSort.le : IdxSort → IdxSort → Bool
  | .str c, .str d => c.le d
  | .pred S₁, .pred S₂ =>
    all₂ StrSort.le S₂.sorts S₁.sorts &&
      S₁.reqs.all (fun α => decide (α ∈ S₂.reqs)) &&
      S₂.reqs.all (fun α => decide (α ∈ S₁.reqs)) &&
      S₂.fds.all (FunDep.derives S₁.fds)
  | _, _ => false

mutual
/-- Decides `κ₁ ≤ κ₂`. -/
def Kind.le : Kind → Kind → Bool
  | .star, .star => true
  | .starPlus, .starPlus => true
  | .starPlus, .star => true
  | .arrow κ₁ ρ₁, .arrow κ₂ ρ₂ => κ₁.ge κ₂ && ρ₁.le ρ₂
  | .all _ q₁ κ₁, .all _ q₂ κ₂ => q₂.le q₁ && κ₁.le κ₂
  | .imp φ₁ κ₁, .imp φ₂ κ₂ => decide (φ₁ = φ₂) && κ₁.le κ₂
  | _, _ => false

/-- Decides `κ₂ ≤ κ₁`. (Defined separately from `Kind.le` so that both are structurally recursive
on their first argument.) -/
def Kind.ge : Kind → Kind → Bool
  | .star, .star => true
  | .starPlus, .starPlus => true
  | .star, .starPlus => true
  | .arrow κ₁ ρ₁, .arrow κ₂ ρ₂ => κ₁.le κ₂ && ρ₁.ge ρ₂
  | .all _ q₁ κ₁, .all _ q₂ κ₂ => q₁.le q₂ && κ₁.ge κ₂
  | .imp φ₁ κ₁, .imp φ₂ κ₂ => decide (φ₁ = φ₂) && κ₁.ge κ₂
  | _, _ => false
end

/-! ## Printing in error messages -/

/-- Names for printing the index variables of `Ω`. -/
def Ctx.displayNames (Ω : Ctx) : List String := Pretty.displayNames Ω.names

/-- Names for printing the type variables of `Γ`. -/
def KCtx.displayNames (Γ : KCtx) : List String := Pretty.displayNames (Γ.map Prod.fst)

/-- Printing in the predicate context `Δ` and the sort context `Ω`. -/
def Ctx.ppAtom (Ω : Ctx) (Δ : PCtx) (e : Atom) : String :=
  Pretty.ppAtom Δ.names Ω.displayNames e
def Ctx.ppPredApp (Ω : Ctx) (Δ : PCtx) (α : PredApp) : String :=
  Pretty.ppPredApp Δ.names Ω.displayNames α
def Ctx.ppFormula (Ω : Ctx) (Δ : PCtx) (φ : Formula) : String :=
  Pretty.ppFormula Δ.names Ω.displayNames φ
def Ctx.ppIdxSort (Ω : Ctx) (Δ : PCtx) (q : IdxSort) : String :=
  Pretty.ppIdxSort Δ.names Ω.displayNames q
def Ctx.ppKind (Ω : Ctx) (Δ : PCtx) (κ : Kind) : String :=
  Pretty.ppKind Δ.names Ω.displayNames κ
def Ctx.ppTy (Ω : Ctx) (Δ : PCtx) (Γ : KCtx) (τ : Ty) : String :=
  Pretty.ppTy Δ.names Ω.displayNames Γ.displayNames τ

/-- The hypotheses of `Ω`, for error messages. Omits `true`. -/
def Ctx.ppHyps (Ω : Ctx) (Δ : PCtx) : String :=
  let visible : Formula → Bool
    | .true => false
    | .app _ => true
  match Ω.hyps.filter visible with
  | [] => "the context contains no proofs"
  | hs => s!"the context contains proofs of {", ".intercalate (hs.map (Ω.ppFormula Δ))}"

/-! ## Index level -/

/-- Decides `Ω ⊩ φ`. -/
def Ctx.entails (Ω : Ctx) (φ : Formula) : Bool := decide (Ω.Entails φ)

/-- Check the arguments of the predicate application `α` against the string sorts of the formals.
-/
def checkArgs (Δ : PCtx) (Ω : Ctx) (α : PredApp) : List Atom → List StrSort → Except String Unit
  | [], [] => pure ()
  | e :: es, c :: cs => do
    match e.sortIn Δ Ω with
    | some (.str d) =>
      ensure (d.le c) s!"argument {Ω.ppAtom Δ e} of {Ω.ppPredApp Δ α} has sort {ppStrSort d}, \
        which is not a subsort of {ppStrSort c}"
    | some q =>
      throw s!"argument {Ω.ppAtom Δ e} of {Ω.ppPredApp Δ α} has sort {Ω.ppIdxSort Δ q}, \
        but a string is expected"
    | none => throw s!"unbound index variable {Ω.ppAtom Δ e} in {Ω.ppPredApp Δ α}"
    checkArgs Δ Ω α es cs
  | _, _ => throw s!"{Ω.ppPredApp Δ α} is applied to the wrong number of arguments"

/-- Check that `Ω` entails each requirement of a signature, instantiated with the arguments of `α`.
-/
def checkReqs (Δ : PCtx) (Ω : Ctx) (α : PredApp) : List PredApp → Except String Unit
  | [] => pure ()
  | r :: rs => do
    let r' := r.inst α.args
    ensure (Ω.entails (.app r')) s!"{Ω.ppPredApp Δ α} requires a proof of {Ω.ppPredApp Δ r'}, \
      which is not in the context ({Ω.ppHyps Δ})"
    checkReqs Δ Ω α rs

/-- Decides `Δ; Ω ⊢ φ prop`. -/
def checkFormula (Δ : PCtx) (Ω : Ctx) : Formula → Except String Unit
  | .true => pure ()
  | .app α => do
    let S ← match α.head.sortIn Δ Ω with
      | some (.pred S) => pure S
      | some q =>
        throw s!"{Ω.ppAtom Δ α.head} is applied as a predicate in {Ω.ppPredApp Δ α}, \
          but it has sort {Ω.ppIdxSort Δ q}"
      | none => throw s!"unbound index variable {Ω.ppAtom Δ α.head} in {Ω.ppPredApp Δ α}"
    ensure (α.args.length == S.arity) s!"{Ω.ppAtom Δ α.head} takes {S.arity} string \
      argument(s), but is applied to {α.args.length} in {Ω.ppPredApp Δ α}"
    checkArgs Δ Ω α α.args S.sorts
    checkReqs Δ Ω α S.reqs

/-- Decides `Δ; Ω ⊢ φ₁, …, φₖ hyps`. -/
def checkHyps (Δ : PCtx) (Ω : Ctx) : List Formula → Except String Unit
  | [] => pure ()
  | φ :: φs => do
    checkFormula Δ Ω φ
    checkHyps Δ (.hyp φ :: Ω) φs

/-- Decides `⊢ c strsort` for each sort of a list. -/
def checkStrSorts : List StrSort → Except String Unit
  | [] => pure ()
  | c :: cs => do checkStrSort c; checkStrSorts cs

/-- Decides `Δ; Ω ⊢ q`. -/
def checkSort (Δ : PCtx) (Ω : Ctx) : IdxSort → Except String Unit
  | .str c => checkStrSort c
  | .pred S => within s!"in the signature {Ω.ppIdxSort Δ (.pred S)}" do
    checkStrSorts S.sorts
    checkHyps Δ (Ω.bindStrs S.formals) (S.reqs.map .app)
    ensure (S.fds.all (FunDep.wf S.arity)) "a functional dependency must have formals on both \
      sides of the arrow, and only formals"

/-- Decides `Δ ⊢ Ω`. Each entry is checked against the entries after it. -/
def checkCtx (Δ : PCtx) : Ctx → Except String Unit
  | [] => pure ()
  | .var x q :: Ω => do
    checkCtx Δ Ω
    within s!"in the declaration of {x}" (checkSort Δ Ω q)
  | .hyp φ :: Ω => do
    checkCtx Δ Ω
    checkFormula Δ Ω φ

/-! ## Kind level -/

/-- Decides `Δ; Ω ⊢ κ`. -/
def checkKind (Δ : PCtx) (Ω : Ctx) : Kind → Except String Unit
  | .star => pure ()
  | .starPlus => pure ()
  | .arrow κ ρ => do
    checkKind Δ Ω κ
    checkKind Δ Ω ρ
  | .all x q κ => do
    checkSort Δ Ω q
    checkKind Δ (.var x q :: Ω) κ
  | .imp φ κ => do
    checkFormula Δ Ω φ
    checkKind Δ (.hyp φ :: Ω) κ

/-- Computes `κ'` such that `Ω ⊢ κ ⇝ κ'`. -/
def discharge (Δ : PCtx) (Ω : Ctx) : Kind → Except String Kind
  | .imp φ κ => do
    ensure (Ω.entails φ) s!"a proof of {Ω.ppFormula Δ φ} is required, but it is not in the \
      context ({Ω.ppHyps Δ})"
    discharge Δ Ω κ
  | κ => pure κ

/-! ## Kinding -/

mutual

/-- Synthesizes the kind of a type: `kindOf Δ Ω Γ τ = .ok κ` exactly when
`Δ; Ω | Γ ⊢ τ : κ`. -/
def kindOf (Δ : PCtx) (Ω : Ctx) (Γ : KCtx) : Ty → Except String Kind
  | .var X =>
    match Γ.lookup X with
    | some κ => pure κ
    | none => throw s!"unbound type variable #{X}"
  | .dict x c _ gs τ => do
    let Ω' : Ctx := Entry.var x (.str c) :: Ω
    let loc := s!"in the dictionary over {Ω'.ppAtom Δ (.var 0)}"
    within loc (checkStrSort c)
    within loc (checkHyps Δ Ω' gs)
    let κ ← within loc (kindOf Δ (Ctx.assume Ω' gs) Γ.shift τ)
    ensure (κ.le .star) s!"{loc}: the value type has kind {(Ctx.assume Ω' gs).ppKind Δ κ}, which \
      is not a subkind of *"
    pure .star
  | .record fs => do
    ensure (!fs.isEmpty) "a record must have at least one field"
    ensure (decide (fs.map Prod.fst).Nodup) s!"the labels of the record \
      {Ω.ppTy Δ Γ (.record fs)} are not distinct"
    let κs ← kindOfFields Δ Ω Γ fs
    pure (Kind.join κs)
  | .refine x c φ => do
    within s!"in the refinement {Ω.ppTy Δ Γ (.refine x c φ)}" do
      checkStrSort c
      checkFormula Δ (.var x (.str c) :: Ω) φ
    pure .starPlus
  | .ilam x q τ => do
    checkSort Δ Ω q
    let κ ← kindOf Δ (.var x q :: Ω) Γ.shift τ
    pure (.all x q κ)
  | .plam φ τ => do
    checkFormula Δ Ω φ
    let κ ← kindOf Δ (.hyp φ :: Ω) Γ τ
    pure (.imp φ κ)
  | .tlam X κ τ => do
    checkKind Δ Ω κ
    let ρ ← kindOf Δ Ω ((X, κ) :: Γ) τ
    pure (.arrow κ ρ)
  | .tapp τ σ => do
    let κτ ← kindOf Δ Ω Γ τ
    let κσ ← kindOf Δ Ω Γ σ
    match κτ with
    | .arrow κ ρ =>
      ensure (κσ.le κ) s!"in {Ω.ppTy Δ Γ (.tapp τ σ)}: the argument has kind {Ω.ppKind Δ κσ}, \
        which is not a subkind of {Ω.ppKind Δ κ}"
      pure ρ
    | _ => throw s!"in {Ω.ppTy Δ Γ (.tapp τ σ)}: {Ω.ppTy Δ Γ τ} has kind {Ω.ppKind Δ κτ}, so it \
        cannot be applied to a type"
  | .iapp τ e => do
    let κτ ← kindOf Δ Ω Γ τ
    match κτ with
    | .all _ q κ =>
      let q' ← match e.sortIn Δ Ω with
        | some q' => pure q'
        | none => throw s!"unbound index variable {Ω.ppAtom Δ e}"
      ensure (q'.le q) s!"in {Ω.ppTy Δ Γ (.iapp τ e)}: {Ω.ppAtom Δ e} has sort \
        {Ω.ppIdxSort Δ q'}, which is not a subsort of {Ω.ppIdxSort Δ q}"
      within s!"in {Ω.ppTy Δ Γ (.iapp τ e)}" (discharge Δ Ω (κ.inst e))
    | _ => throw s!"in {Ω.ppTy Δ Γ (.iapp τ e)}: {Ω.ppTy Δ Γ τ} has kind {Ω.ppKind Δ κτ}, so it \
        cannot be applied to an index"
  | .tlet X τ σ => do
    let κ ← within s!"in the definition of type {X}" (kindOf Δ Ω Γ τ)
    kindOf Δ Ω ((X, κ) :: Γ) σ

/-- The kinds of the fields of a record, each of which must be a subkind of `*`. -/
def kindOfFields (Δ : PCtx) (Ω : Ctx) (Γ : KCtx) : List (String × Ty) → Except String (List Kind)
  | [] => pure []
  | (l, τ) :: fs => do
    let κ ← within s!"in field {l}" (kindOf Δ Ω Γ τ)
    ensure (κ.le .star) s!"in field {l}: the field's type has kind {Ω.ppKind Δ κ}, which is not \
      a subkind of *"
    let κs ← kindOfFields Δ Ω Γ fs
    pure (κ :: κs)

end

/-- Decides `Δ ⊢ ds decls`. -/
def checkDecls (Δ : PCtx) : PCtx → Except String Unit
  | [] => pure ()
  | (P, S) :: ds => do
    within s!"in the declaration of {P}" (checkSort Δ [] (.pred S))
    checkDecls (Δ ++ [(P, S)]) ds

/-- Decides `⊢ Δ`. -/
def checkPCtx (Δ : PCtx) : Except String Unit := checkDecls [] Δ

/-- Checks that `S` is a schema, returning the kind of its body. -/
def checkSchema (S : Schema) : Except String Kind := do
  checkPCtx S.preds
  let κ ← kindOf S.preds [] [] S.body
  ensure (κ.le .star) s!"the schema has kind {Ctx.ppKind [] S.preds κ}, which is not a \
    subkind of *"
  pure κ

/-- Whether `S` is a schema. -/
def isSchema (S : Schema) : Bool :=
  match checkSchema S with
  | .ok _ => true
  | .error _ => false

end SchemaTypes.Surface
