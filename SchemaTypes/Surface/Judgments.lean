import SchemaTypes.Util
import SchemaTypes.Surface.Context

/-!
# Judgments of the surface language

These are the declarative rules of section "Surface judgments" of `doc/surface-and-core.tex`,
adapted to the representation described in `SchemaTypes.Surface.Syntax`. Constructor names follow
the rule names of the paper (`C-Str` is `StrSort.Le.str`, `K-IndApp` is `HasKind.iapp`, and so on).

All judgments are syntax-directed. `SchemaTypes.Surface.Correctness` proves that the executable
checker of `SchemaTypes.Surface.Check` decides each of them.

## Differences from the paper

* Proof parameters are hypotheses (see `SchemaTypes.Surface.Syntax`), so there are rules
  `KF-Imp`, `SK-Imp` and `K-PrfAbs` for the non-binding formers `Kind.imp` and `Ty.plam`, and
  rule `Q-Prf` is subsumed by `SK-Imp`, which requires the two formulas to be identical.
* Variables are de Bruijn indices, so `S-Pred` and `Ctx-Ext` have no freshness side conditions,
  and `Q-Pred` and `SK-All` need not rename binders.
* `K-Record` additionally requires the record to be nonempty and its labels to be distinct; the
  paper states both as syntactic invariants.
-/

namespace SchemaTypes.Surface

/-! ## Index level -/

/-- `c ≤ d`: string subsorting. -/
inductive StrSort.Le : StrSort → StrSort → Prop
  /-- `C-Str` -/
  | str : StrSort.Le c .str
  /-- `C-Lit` -/
  | lit : StrSort.Le (.lit s) (.lit s)
  /-- `C-StrPlus` (not in the specification) -/
  | strPlus : StrSort.Le .strPlus .strPlus
  /-- `C-LitPlus` (not in the specification): a nonempty literal is a nonempty string -/
  | litPlus (h : s ≠ "") : StrSort.Le (.lit s) .strPlus

instance : LE StrSort := ⟨StrSort.Le⟩

/-- `q ≤ q'`: subsorting. -/
inductive IdxSort.Le : IdxSort → IdxSort → Prop
  /-- String subsorting, lifted to sorts. -/
  | str : c ≤ d → IdxSort.Le (.str c) (.str d)
  /-- `Q-Pred`: a predicate may be used where one with a different signature is expected if it
  accepts at least the same strings and requires the same proofs. -/
  | pred : Forall₂ (· ≤ ·) S₂.sorts S₁.sorts → (∀ α, α ∈ S₁.reqs ↔ α ∈ S₂.reqs) →
      IdxSort.Le (.pred S₁) (.pred S₂)

instance : LE IdxSort := ⟨IdxSort.Le⟩

/-- `Ω ⊢ φ prop`: formula formation. -/
inductive WfFormula : Ctx → Formula → Prop
  /-- `F-True` -/
  | true : WfFormula Ω .true
  /-- `F-App`: the head is a predicate variable; the arguments are strings of the right sorts;
  and the context entails each requirement of the signature, instantiated with the arguments. -/
  | app : α.head.sortIn Ω = some (.pred S) →
      Forall₂ (fun e c => ∃ d, e.sortIn Ω = some (.str d) ∧ d ≤ c) α.args S.sorts →
      (∀ r ∈ S.reqs, Ω.Entails (.app (r.inst α.args))) →
      WfFormula Ω (.app α)

/-- `Ω ⊢ φ₁, …, φₖ hyps`: each formula is a proposition under the assumption that the formulas
before it hold. Used for the guards of a dictionary and the proof section of a signature. -/
inductive WfHyps : Ctx → List Formula → Prop
  | nil : WfHyps Ω []
  | cons : WfFormula Ω φ → WfHyps (.hyp φ :: Ω) φs → WfHyps Ω (φ :: φs)

/-- `Ω ⊢ q`: sort formation. -/
inductive WfSort : Ctx → IdxSort → Prop
  /-- `S-Str` -/
  | str : WfSort Ω (.str c)
  /-- `S-Pred`: each requirement is a proposition under the string formals and the requirements
  before it. -/
  | pred : WfHyps (Ω.bindStrs S.formals) (S.reqs.map .app) → WfSort Ω (.pred S)

/-- `Ω ⊢`: sort context formation. Unlike the original Lean formalization, this is not
parameterized by a second context: a context is a single list, and each entry is checked against
the entries after it. -/
inductive WfCtx : Ctx → Prop
  /-- `Ctx-Empty` -/
  | nil : WfCtx []
  /-- `Ctx-Ext` -/
  | var : WfCtx Ω → WfSort Ω q → WfCtx (.var x q :: Ω)
  /-- `Ctx-Ext`, for a hypothesis -/
  | hyp : WfCtx Ω → WfFormula Ω φ → WfCtx (.hyp φ :: Ω)

/-! ## Kinds -/

/-- `Ω ⊢ κ`: kind formation. -/
inductive WfKind : Ctx → Kind → Prop
  /-- `KF-Proper` -/
  | star : WfKind Ω .star
  /-- `KF-Populated` -/
  | starPlus : WfKind Ω .starPlus
  /-- `KF-Arrow` -/
  | arrow : WfKind Ω κ → WfKind Ω ρ → WfKind Ω (.arrow κ ρ)
  /-- `KF-All` -/
  | all : WfSort Ω q → WfKind (.var x q :: Ω) κ → WfKind Ω (.all x q κ)
  /-- `KF-Imp` (`KF-All` for a proof parameter) -/
  | imp : WfFormula Ω φ → WfKind (.hyp φ :: Ω) κ → WfKind Ω (.imp φ κ)

/-- `κ ≤ κ'`: subkinding. -/
inductive Kind.Le : Kind → Kind → Prop
  /-- `SK-Proper` -/
  | star : Kind.Le .star .star
  /-- `SK-Populated` -/
  | starPlus : Kind.Le .starPlus .starPlus
  /-- `SK-Forget` -/
  | forget : Kind.Le .starPlus .star
  /-- `SK-Arrow` -/
  | arrow : Kind.Le κ₂ κ₁ → Kind.Le ρ₁ ρ₂ → Kind.Le (.arrow κ₁ ρ₁) (.arrow κ₂ ρ₂)
  /-- `SK-All` -/
  | all : q₂ ≤ q₁ → Kind.Le κ₁ κ₂ → Kind.Le (.all x q₁ κ₁) (.all y q₂ κ₂)
  /-- `SK-Imp` (`SK-All` with `Q-Prf`) -/
  | imp : Kind.Le κ₁ κ₂ → Kind.Le (.imp φ κ₁) (.imp φ κ₂)

instance : LE Kind := ⟨Kind.Le⟩

/-- Whether a kind begins with a proof parameter. -/
def Kind.isImp : Kind → Bool
  | .imp _ _ => true
  | _ => false

/-- `Ω ⊢ κ ⇝ κ'`: discharging the leading proof parameters of `κ` leaves `κ'`. -/
inductive Discharge : Ctx → Kind → Kind → Prop
  /-- `D-Prf` -/
  | prf : Ω.Entails φ → Discharge Ω κ κ' → Discharge Ω (.imp φ κ) κ'
  /-- `D-Done` -/
  | done : κ.isImp = false → Discharge Ω κ κ

/-! ## Kinding -/

/-- `Ω | Γ ⊢ τ : κ`: kinding. -/
inductive HasKind : Ctx → KCtx → Ty → Kind → Prop
  /-- `K-Var` -/
  | var : Γ.lookup X = some κ → HasKind Ω Γ (.var X) κ
  /-- `K-Dict`: each guard is checked under the guards before it, and the value type under all of
  them. Total and subset dictionaries are kinded alike: neither is populated, because no string
  need satisfy the guards. -/
  | dict : WfHyps (.var x (.str c) :: Ω) gs →
      HasKind (Ctx.assume (.var x (.str c) :: Ω) gs) Γ.shift τ κ → κ ≤ .star →
      HasKind Ω Γ (.dict x c m gs τ) .star
  /-- `K-Record`: `k f` is the kind of field `f`. -/
  | record {k : String × Ty → Kind} :
      fs ≠ [] → (fs.map Prod.fst).Nodup →
      (∀ f ∈ fs, HasKind Ω Γ f.2 (k f)) → (∀ f ∈ fs, k f ≤ .star) →
      HasKind Ω Γ (.record fs) (Kind.join (fs.map k))
  /-- `K-Refine` -/
  | refine : WfFormula (.var x (.str c) :: Ω) φ → HasKind Ω Γ (.refine x c φ) .starPlus
  /-- `K-IndAbs` -/
  | ilam : WfSort Ω q → HasKind (.var x q :: Ω) Γ.shift τ κ →
      HasKind Ω Γ (.ilam x q τ) (.all x q κ)
  /-- `K-PrfAbs` (`K-IndAbs` for a proof parameter) -/
  | plam : WfFormula Ω φ → HasKind (.hyp φ :: Ω) Γ τ κ → HasKind Ω Γ (.plam φ τ) (.imp φ κ)
  /-- `K-TyAbs` -/
  | tlam : WfKind Ω κ → HasKind Ω ((X, κ) :: Γ) τ ρ → HasKind Ω Γ (.tlam X κ τ) (.arrow κ ρ)
  /-- `K-TyApp` -/
  | tapp : HasKind Ω Γ τ (.arrow κ ρ) → HasKind Ω Γ σ κ' → κ' ≤ κ →
      HasKind Ω Γ (.tapp τ σ) ρ
  /-- `K-IndApp`: apply to one atom, then discharge the proof parameters that follow. -/
  | iapp : HasKind Ω Γ τ (.all x q κ) → e.sortIn Ω = some q' → q' ≤ q →
      Discharge Ω (κ.inst e) κ' → HasKind Ω Γ (.iapp τ e) κ'
  /-- `K-Let` -/
  | tlet : HasKind Ω Γ τ κ → HasKind Ω ((X, κ) :: Γ) σ ρ → HasKind Ω Γ (.tlet X τ σ) ρ

/-- `S` is a well-formed schema: its predicate declarations form a well-formed sort context, and
its body is a type of a subkind of `*` in that context. The body may mention the declared
predicates, but no type variables. -/
def IsSchema (S : Schema) : Prop :=
  WfCtx S.ctx ∧ ∃ κ, HasKind S.ctx [] S.body κ ∧ κ ≤ .star

end SchemaTypes.Surface
