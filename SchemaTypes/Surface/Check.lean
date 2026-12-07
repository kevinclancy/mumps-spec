import SchemaTypes.Surface.Judgments
import SchemaTypes.Surface.Pretty

/-!
# The kind checker

An executable kind checker for the surface language. `kindOf Ω Γ τ` synthesizes the kind of `τ`,
or fails with a message explaining why `τ` has no kind.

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

/-- Decides `c ≤ d`. -/
def StrSort.le : StrSort → StrSort → Bool
  | _, .str => true
  | .strPlus, .strPlus => true
  | .lit s, .strPlus => s != ""
  | .lit s, .lit t => decide (s = t)
  | .str, .strPlus | .str, .lit _ | .strPlus, .lit _ => false

/-- Decides `q ≤ q'`. -/
def IdxSort.le : IdxSort → IdxSort → Bool
  | .str c, .str d => c.le d
  | .pred S₁, .pred S₂ =>
    all₂ StrSort.le S₂.sorts S₁.sorts &&
      S₁.reqs.all (fun α => decide (α ∈ S₂.reqs)) &&
      S₂.reqs.all (fun α => decide (α ∈ S₁.reqs))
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

def Ctx.ppAtom (Ω : Ctx) (e : Atom) : String := Pretty.ppAtom Ω.displayNames e
def Ctx.ppPredApp (Ω : Ctx) (α : PredApp) : String := Pretty.ppPredApp Ω.displayNames α
def Ctx.ppFormula (Ω : Ctx) (φ : Formula) : String := Pretty.ppFormula Ω.displayNames φ
def Ctx.ppIdxSort (Ω : Ctx) (q : IdxSort) : String := Pretty.ppIdxSort Ω.displayNames q
def Ctx.ppKind (Ω : Ctx) (κ : Kind) : String := Pretty.ppKind Ω.displayNames κ
def Ctx.ppTy (Ω : Ctx) (Γ : KCtx) (τ : Ty) : String := Pretty.ppTy Ω.displayNames Γ.displayNames τ

/-- The hypotheses of `Ω`, for error messages. Omits `true`. -/
def Ctx.ppHyps (Ω : Ctx) : String :=
  let visible : Formula → Bool
    | .true => false
    | .app _ => true
  match Ω.hyps.filter visible with
  | [] => "the context contains no proofs"
  | hs => s!"the context contains proofs of {", ".intercalate (hs.map Ω.ppFormula)}"

/-! ## Index level -/

/-- Decides `Ω ⊩ φ`. -/
def Ctx.entails (Ω : Ctx) (φ : Formula) : Bool := decide (Ω.Entails φ)

/-- Check the arguments of the predicate application `α` against the string sorts of the formals.
-/
def checkArgs (Ω : Ctx) (α : PredApp) : List Atom → List StrSort → Except String Unit
  | [], [] => pure ()
  | e :: es, c :: cs => do
    match e.sortIn Ω with
    | some (.str d) =>
      ensure (d.le c) s!"argument {Ω.ppAtom e} of {Ω.ppPredApp α} has sort {ppStrSort d}, \
        which is not a subsort of {ppStrSort c}"
    | some q =>
      throw s!"argument {Ω.ppAtom e} of {Ω.ppPredApp α} has sort {Ω.ppIdxSort q}, \
        but a string is expected"
    | none => throw s!"unbound index variable {Ω.ppAtom e} in {Ω.ppPredApp α}"
    checkArgs Ω α es cs
  | _, _ => throw s!"{Ω.ppPredApp α} is applied to the wrong number of arguments"

/-- Check that `Ω` entails each requirement of a signature, instantiated with the arguments of `α`.
-/
def checkReqs (Ω : Ctx) (α : PredApp) : List PredApp → Except String Unit
  | [] => pure ()
  | r :: rs => do
    let r' := r.inst α.args
    ensure (Ω.entails (.app r')) s!"{Ω.ppPredApp α} requires a proof of {Ω.ppPredApp r'}, \
      which is not in the context ({Ω.ppHyps})"
    checkReqs Ω α rs

/-- Decides `Ω ⊢ φ prop`. -/
def checkFormula (Ω : Ctx) : Formula → Except String Unit
  | .true => pure ()
  | .app α => do
    let S ← match α.head.sortIn Ω with
      | some (.pred S) => pure S
      | some q =>
        throw s!"{Ω.ppAtom α.head} is applied as a predicate in {Ω.ppPredApp α}, \
          but it has sort {Ω.ppIdxSort q}"
      | none => throw s!"unbound index variable {Ω.ppAtom α.head} in {Ω.ppPredApp α}"
    ensure (α.args.length == S.arity) s!"{Ω.ppAtom α.head} takes {S.arity} string \
      argument(s), but is applied to {α.args.length} in {Ω.ppPredApp α}"
    checkArgs Ω α α.args S.sorts
    checkReqs Ω α S.reqs

/-- Decides `Ω ⊢ φ₁, …, φₖ hyps`. -/
def checkHyps (Ω : Ctx) : List Formula → Except String Unit
  | [] => pure ()
  | φ :: φs => do
    checkFormula Ω φ
    checkHyps (.hyp φ :: Ω) φs

/-- Decides `Ω ⊢ q`. -/
def checkSort (Ω : Ctx) : IdxSort → Except String Unit
  | .str _ => pure ()
  | .pred S => within s!"in the signature {Ω.ppIdxSort (.pred S)}" <|
    checkHyps (Ω.bindStrs S.formals) (S.reqs.map .app)

/-- Decides `Ω ⊢`. Each entry is checked against the entries after it. -/
def checkCtx : Ctx → Except String Unit
  | [] => pure ()
  | .var x q :: Ω => do
    checkCtx Ω
    within s!"in the declaration of {x}" (checkSort Ω q)
  | .hyp φ :: Ω => do
    checkCtx Ω
    checkFormula Ω φ

/-! ## Kind level -/

/-- Decides `Ω ⊢ κ`. -/
def checkKind (Ω : Ctx) : Kind → Except String Unit
  | .star => pure ()
  | .starPlus => pure ()
  | .arrow κ ρ => do
    checkKind Ω κ
    checkKind Ω ρ
  | .all x q κ => do
    checkSort Ω q
    checkKind (.var x q :: Ω) κ
  | .imp φ κ => do
    checkFormula Ω φ
    checkKind (.hyp φ :: Ω) κ

/-- Computes `κ'` such that `Ω ⊢ κ ⇝ κ'`. -/
def discharge (Ω : Ctx) : Kind → Except String Kind
  | .imp φ κ => do
    ensure (Ω.entails φ) s!"a proof of {Ω.ppFormula φ} is required, but it is not in the \
      context ({Ω.ppHyps})"
    discharge Ω κ
  | κ => pure κ

/-! ## Kinding -/

mutual

/-- Synthesizes the kind of a type: `kindOf Ω Γ τ = .ok κ` exactly when `Ω | Γ ⊢ τ : κ`. -/
def kindOf (Ω : Ctx) (Γ : KCtx) : Ty → Except String Kind
  | .var X =>
    match Γ.lookup X with
    | some κ => pure κ
    | none => throw s!"unbound type variable #{X}"
  | .dict x c _ gs τ => do
    let Ω' : Ctx := Entry.var x (.str c) :: Ω
    let loc := s!"in the dictionary over {Pretty.ppAtom Ω'.displayNames (.var 0)}"
    within loc (checkHyps Ω' gs)
    let κ ← within loc (kindOf (Ctx.assume Ω' gs) Γ.shift τ)
    ensure (κ.le .star) s!"{loc}: the value type has kind {(Ctx.assume Ω' gs).ppKind κ}, which \
      is not a subkind of *"
    pure .star
  | .record fs => do
    ensure (!fs.isEmpty) "a record must have at least one field"
    ensure (decide (fs.map Prod.fst).Nodup) s!"the labels of the record \
      {Ω.ppTy Γ (.record fs)} are not distinct"
    let κs ← kindOfFields Ω Γ fs
    pure (Kind.join κs)
  | .refine x c φ => do
    within s!"in the refinement {Ω.ppTy Γ (.refine x c φ)}" <|
      checkFormula (.var x (.str c) :: Ω) φ
    pure .starPlus
  | .ilam x q τ => do
    checkSort Ω q
    let κ ← kindOf (.var x q :: Ω) Γ.shift τ
    pure (.all x q κ)
  | .plam φ τ => do
    checkFormula Ω φ
    let κ ← kindOf (.hyp φ :: Ω) Γ τ
    pure (.imp φ κ)
  | .tlam X κ τ => do
    checkKind Ω κ
    let ρ ← kindOf Ω ((X, κ) :: Γ) τ
    pure (.arrow κ ρ)
  | .tapp τ σ => do
    let κτ ← kindOf Ω Γ τ
    let κσ ← kindOf Ω Γ σ
    match κτ with
    | .arrow κ ρ =>
      ensure (κσ.le κ) s!"in {Ω.ppTy Γ (.tapp τ σ)}: the argument has kind {Ω.ppKind κσ}, \
        which is not a subkind of {Ω.ppKind κ}"
      pure ρ
    | _ => throw s!"in {Ω.ppTy Γ (.tapp τ σ)}: {Ω.ppTy Γ τ} has kind {Ω.ppKind κτ}, so it \
        cannot be applied to a type"
  | .iapp τ e => do
    let κτ ← kindOf Ω Γ τ
    match κτ with
    | .all _ q κ =>
      let q' ← match e.sortIn Ω with
        | some q' => pure q'
        | none => throw s!"unbound index variable {Ω.ppAtom e}"
      ensure (q'.le q) s!"in {Ω.ppTy Γ (.iapp τ e)}: {Ω.ppAtom e} has sort \
        {Ω.ppIdxSort q'}, which is not a subsort of {Ω.ppIdxSort q}"
      within s!"in {Ω.ppTy Γ (.iapp τ e)}" (discharge Ω (κ.inst e))
    | _ => throw s!"in {Ω.ppTy Γ (.iapp τ e)}: {Ω.ppTy Γ τ} has kind {Ω.ppKind κτ}, so it \
        cannot be applied to an index"
  | .tlet X τ σ => do
    let κ ← within s!"in the definition of type {X}" (kindOf Ω Γ τ)
    kindOf Ω ((X, κ) :: Γ) σ

/-- The kinds of the fields of a record, each of which must be a subkind of `*`. -/
def kindOfFields (Ω : Ctx) (Γ : KCtx) : List (String × Ty) → Except String (List Kind)
  | [] => pure []
  | (l, τ) :: fs => do
    let κ ← within s!"in field {l}" (kindOf Ω Γ τ)
    ensure (κ.le .star) s!"in field {l}: the field's type has kind {Ω.ppKind κ}, which is not \
      a subkind of *"
    let κs ← kindOfFields Ω Γ fs
    pure (κ :: κs)

end

/-- Checks that `S` is a schema, returning the kind of its body. -/
def checkSchema (S : Schema) : Except String Kind := do
  checkCtx S.ctx
  let κ ← kindOf S.ctx [] S.body
  ensure (κ.le .star) s!"the schema has kind {S.ctx.ppKind κ}, which is not a subkind of *"
  pure κ

/-- Whether `S` is a schema. -/
def isSchema (S : Schema) : Bool :=
  match checkSchema S with
  | .ok _ => true
  | .error _ => false

end SchemaTypes.Surface
