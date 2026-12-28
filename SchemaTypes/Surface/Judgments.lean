import SchemaTypes.Util
import SchemaTypes.Surface.Context
import SchemaTypes.Surface.Sorts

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
* The declared predicates of a schema form a separate context `Δ` (`PCtx`), which every judgment
  takes as a parameter: `Δ; Ω ⊢ φ prop`, `Δ; Ω | Γ ⊢ τ : κ`, and so on. An atom refers to a
  declared predicate with `Atom.glob` (rule `A-Glob`). `WfPCtx` checks the declarations.
* The paper's dictionaries, records and string refinements are special cases of one former, the
  node type (`Ty.node`), so `K-Dict`, `K-Record` and `K-Refine` become one rule, `K-Node`. A node
  type may hold a string at its root, and may have labels and several key families at once. It
  must have at least one of these, and its labels must be distinct; the paper states both as
  syntactic invariants of records. Its key families must be told apart from its labels and from
  each other by their key sorts (`Family.Separate`).
* A predicate signature may declare functional dependencies among its formals, which the paper
  does not have. `S-Pred` checks that they are well formed, and `Q-Pred` that the dependencies of
  the predicate passed derive those of the signature expected.
* String sorts include tuple, `tuple +`, union, `without` and `from` sorts, which the paper does not
  have. They need
  a formation judgment `⊢ c strsort` (`StrSort.Wf`), which `S-Str`, `S-Pred` and `K-Node` (for
  the root and the key sorts) check, and more subsorting rules.
-/

namespace SchemaTypes.Surface

/-! ## Index level -/

/-- `c ≤ d`: string subsorting. Only `C-Str` and `C-Lit` are in the specification. -/
inductive StrSort.Le : StrSort → StrSort → Prop
  /-- `C-Str`: every string sort is a subsort of `str` -/
  | str : StrSort.Le c .str
  /-- `C-StrPlus`: a sort of nonempty strings is a subsort of `str+` -/
  | strPlus : c.nonempty = true → StrSort.Le c .strPlus
  /-- `C-Lit` -/
  | lit : StrSort.Le (.lit s) (.lit s)
  /-- `C-Num`: a sort of canonical numbers is a subsort of `num`, and one of positive canonical
  numbers of `pos` -/
  | num : c.numeric pos = true → StrSort.Le c (.num pos)
  /-- `C-Field`: a tuple with one field is as its field. Field names do not matter. -/
  | field : StrSort.Le c d → StrSort.Le (.tuple x c []) (.tuple y d [])
  /-- `C-Tuple`: tuples with the same delimiters are compared field by field. A field that is optional
  in the subsort is optional in the supersort. -/
  | tuple : (o = true → o' = true) → StrSort.Le c₀ d₀ →
      StrSort.Le (.tuple y c₁ r) (.tuple y' d₁ r') →
      StrSort.Le (.tuple x c₀ ((δ, o, y, c₁) :: r)) (.tuple x' d₀ ((δ, o', y', d₁) :: r'))
  /-- `C-NumTuple`: two sorts `tuple +` are compared field by field. -/
  | numTuple : (pos' = true → pos = true) → StrSort.Le c d →
      StrSort.Le (.numTuple x pos y c) (.numTuple x' pos' y' d)
  /-- `C-UnionL`: a union is a subsort of `d` if each of its alternatives is -/
  | unionL : (∀ a ∈ alts, StrSort.Le a d) → StrSort.Le (.union alts) d
  /-- `C-UnionR`: a subsort of an alternative is a subsort of the union -/
  | unionR : a ∈ alts → StrSort.Le c a → StrSort.Le c (.union alts)
  /-- `C-WithoutL`: excluding characters makes a sort smaller -/
  | withoutL : StrSort.Le c d → StrSort.Le (.without c cs) d
  /-- `C-WithoutR`: a subsort of `d` none of whose strings contain the characters `cs` is a subsort
  of `d` without them -/
  | withoutR : StrSort.Le c d → (∀ ch ∈ cs, c.chars ch = false) → StrSort.Le c (.without d cs)
  /-- `C-FromL`: restricting the characters makes a sort smaller -/
  | onlyL : StrSort.Le c d → StrSort.Le (.only c cs) d
  /-- `C-FromR`: a subsort of `d` whose strings contain only the characters `cs` is a subsort of `d`
  restricted to them -/
  | onlyR : StrSort.Le c d → c.within cs = true → StrSort.Le c (.only d cs)

instance : LE StrSort := ⟨StrSort.Le⟩

/-- `⊢ c strsort`: string sort formation. A string must split into the fields of a tuple in one way,
and belong to at most one alternative of a union. -/
inductive StrSort.Wf : StrSort → Prop
  /-- `SS-Str` -/
  | str : StrSort.Wf .str
  /-- `SS-StrPlus` -/
  | strPlus : StrSort.Wf .strPlus
  /-- `SS-Lit` -/
  | lit : StrSort.Wf (.lit s)
  /-- `SS-Num` -/
  | num : StrSort.Wf (.num pos)
  /-- `SS-Field`: the last field of a tuple needs no delimiter -/
  | field : StrSort.Wf c → StrSort.Wf (.tuple x c [])
  /-- `SS-Tuple`: a field followed by the delimiter `δ` may not contain `δ`, so that the field
  ends at the first occurrence of `δ`. If the next field is optional, so are all those after it, and
  the empty string has their sorts (`StrSort.mayStop`), because they read as the empty string when
  they are absent -/
  | tuple : StrSort.Wf c → c.chars δ = false → StrSort.mayStop o e r = true →
      StrSort.Wf (.tuple y e r) → StrSort.Wf (.tuple x c ((δ, o, y, e) :: r))
  /-- `SS-NumTuple`: what follows the number may not begin with a character that could continue it,
  so that the number ends where a unary `+` stops reading -/
  | numTuple : StrSort.Wf c → c.endsNum = true → StrSort.Wf (.numTuple x pos y c)
  /-- `SS-Union`: the alternatives are pairwise apart, so that at most one of them admits a string -/
  | union : (∀ a ∈ alts, StrSort.Wf a) →
      alts.Pairwise (fun a b => a.apart b = true) → StrSort.Wf (.union alts)
  /-- `SS-Without` -/
  | without : StrSort.Wf c → StrSort.Wf (.without c cs)
  /-- `SS-From` -/
  | only : StrSort.Wf c → StrSort.Wf (.only c cs)

/-- `q ≤ q'`: subsorting. -/
inductive IdxSort.Le : IdxSort → IdxSort → Prop
  /-- String subsorting, lifted to sorts. -/
  | str : c ≤ d → IdxSort.Le (.str c) (.str d)
  /-- `Q-Pred`: a predicate may be used where one with a different signature is expected if it
  accepts at least the same strings, requires the same proofs, and its functional dependencies
  derive the expected ones (`FunDep.derives`, by attribute closure). -/
  | pred : Forall₂ (· ≤ ·) S₂.sorts S₁.sorts → (∀ α, α ∈ S₁.reqs ↔ α ∈ S₂.reqs) →
      (∀ fd ∈ S₂.fds, FunDep.derives S₁.fds fd = true) →
      IdxSort.Le (.pred S₁) (.pred S₂)

instance : LE IdxSort := ⟨IdxSort.Le⟩

/-- `Δ; Ω ⊢ φ prop`: formula formation. -/
inductive WfFormula (Δ : PCtx) : Ctx → Formula → Prop
  /-- `F-True` -/
  | true : WfFormula Δ Ω .true
  /-- `F-App`: the head is a predicate variable; the arguments are strings of the right sorts;
  and the context entails each requirement of the signature, instantiated with the arguments. -/
  | app : α.head.sortIn Δ Ω = some (.pred S) →
      Forall₂ (fun e c => ∃ d, e.sortIn Δ Ω = some (.str d) ∧ d ≤ c) α.args S.sorts →
      (∀ r ∈ S.reqs, Ω.Entails (.app (r.inst α.args))) →
      WfFormula Δ Ω (.app α)

/-- `Δ; Ω ⊢ φ₁, …, φₖ hyps`: each formula is a proposition under the assumption that the formulas
before it hold. Used for the guards of a dictionary and the proof section of a signature. -/
inductive WfHyps (Δ : PCtx) : Ctx → List Formula → Prop
  | nil : WfHyps Δ Ω []
  | cons : WfFormula Δ Ω φ → WfHyps Δ (.hyp φ :: Ω) φs → WfHyps Δ Ω (φ :: φs)

/-- `Δ; Ω ⊢ q`: sort formation. -/
inductive WfSort (Δ : PCtx) : Ctx → IdxSort → Prop
  /-- `S-Str` -/
  | str : c.Wf → WfSort Δ Ω (.str c)
  /-- `S-Pred`: the sort of each formal is well formed, each requirement is a proposition under
  the string formals and the requirements before it, and each functional dependency is well formed
  (`FunDep.wf`). -/
  | pred : (∀ c ∈ S.sorts, c.Wf) → WfHyps Δ (Ω.bindStrs S.formals) (S.reqs.map .app) →
      S.fds.all (FunDep.wf S.arity) = true → WfSort Δ Ω (.pred S)

/-- `Δ ⊢ Ω`: sort context formation. Unlike the original Lean formalization, this is not
parameterized by a second context: a context is a single list, and each entry is checked against
the entries after it. -/
inductive WfCtx (Δ : PCtx) : Ctx → Prop
  /-- `Ctx-Empty` -/
  | nil : WfCtx Δ []
  /-- `Ctx-Ext` -/
  | var : WfCtx Δ Ω → WfSort Δ Ω q → WfCtx Δ (.var x q :: Ω)
  /-- `Ctx-Ext`, for a hypothesis -/
  | hyp : WfCtx Δ Ω → WfFormula Δ Ω φ → WfCtx Δ (.hyp φ :: Ω)

/-! ## Kinds -/

/-- `Δ; Ω ⊢ κ`: kind formation. -/
inductive WfKind (Δ : PCtx) : Ctx → Kind → Prop
  /-- `KF-Proper` -/
  | star : WfKind Δ Ω .star
  /-- `KF-Populated` -/
  | starPlus : WfKind Δ Ω .starPlus
  /-- `KF-Arrow` -/
  | arrow : WfKind Δ Ω κ → WfKind Δ Ω ρ → WfKind Δ Ω (.arrow κ ρ)
  /-- `KF-All` -/
  | all : WfSort Δ Ω q → WfKind Δ (.var x q :: Ω) κ → WfKind Δ Ω (.all x q κ)
  /-- `KF-Imp` (`KF-All` for a proof parameter) -/
  | imp : WfFormula Δ Ω φ → WfKind Δ (.hyp φ :: Ω) κ → WfKind Δ Ω (.imp φ κ)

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

/-- The context after the clause `ψ`: a formula is a hypothesis for the clauses after it. A
`case` is not, because no rule could use it. -/
def Clause.assume (Ω : Ctx) : Clause → Ctx
  | .holds φ => .hyp φ :: Ω
  | .cases _ _ => Ω

mutual
/-- `Δ; Ω ⊢ ψ clause`: clause formation. -/
inductive WfClause (Δ : PCtx) : Ctx → Clause → Prop
  /-- `CL-Formula` -/
  | holds : WfFormula Δ Ω φ → WfClause Δ Ω (.holds φ)
  /-- `CL-Case`: the branches cover the sort of `e`, and their sorts are separate.
  Each branch is checked for a variable of its sort. -/
  | cases : e.sortIn Δ Ω = some (.str c) → c ≤ Branch.sort bs → (∀ b ∈ bs, b.c.Wf) →
      (bs.map (·.c)).Pairwise (fun c d => c.separate d = true) →
      (∀ b ∈ bs, WfClauses Δ (.var b.x (.str b.c) :: Ω) b.body) → WfClause Δ Ω (.cases e bs)
/-- `Δ; Ω ⊢ ψ₁, …, ψₖ clauses`: each clause is well formed under the formulas before it. -/
inductive WfClauses (Δ : PCtx) : Ctx → List Clause → Prop
  | nil : WfClauses Δ Ω []
  | cons : WfClause Δ Ω ψ → WfClauses Δ (ψ.assume Ω) ψs → WfClauses Δ Ω (ψ :: ψs)
end

/-- The root of a node type is well formed: its sort is, and its clauses are, for a variable that
stands for the string at the root. -/
def Root.Wf (Δ : PCtx) (Ω : Ctx) : Option (Root (List Clause)) → Prop
  | none => True
  | some r => r.c.Wf ∧ WfClauses Δ (.var r.x (.str r.c) :: Ω) r.φ

/-- The key families `Fs` of a node type with labels `ls` are *separate*: no family's key sort can
admit a label, and no two families' key sorts can admit the same string. Both are decided by
`StrSort.apart`, as for the alternatives of a union, so a key of the node belongs to
at most one family, and never to a family if it is a label. -/
def Family.Separate {G α : Type} (ls : List String) (Fs : List (Family G α)) : Prop :=
  (∀ F ∈ Fs, ∀ l ∈ ls, F.c.apart (.lit l) = true) ∧
    (Fs.map (·.c)).Pairwise (fun a b => a.apart b = true)

/-- `Δ; Ω | Γ ⊢ τ : κ`: kinding. -/
inductive HasKind (Δ : PCtx) : Ctx → KCtx → Ty → Kind → Prop
  /-- `K-Var` -/
  | var : Γ.lookup X = some κ → HasKind Δ Ω Γ (.var X) κ
  /-- `K-Node`: `k f` is the kind of field `f`, and `kf F` the kind of the value type of the key
  family `F`. The root is a string refinement. In a key family, each guard is checked under the
  guards before it, and the value type under all of them. A node type is populated if it must hold
  a string at its root, or one of its fields is populated. Key families never make it populated,
  because no string need satisfy their guards, and total and subset families are kinded alike. -/
  | node {k : String × Ty → Kind} {kf : Family Formula Ty → Kind} :
      (r.isSome || !fs.isEmpty || !Fs.isEmpty) = true → Root.Wf Δ Ω r →
      (fs.map Prod.fst).Nodup →
      (∀ f ∈ fs, HasKind Δ Ω Γ f.2 (k f)) → (∀ f ∈ fs, k f ≤ .star) →
      (∀ F ∈ Fs, F.c.Wf ∧ WfHyps Δ (.var F.x (.str F.c) :: Ω) F.guards) →
      (∀ F ∈ Fs, HasKind Δ (Ctx.assume (.var F.x (.str F.c) :: Ω) F.guards) Γ.shift F.body
        (kf F)) →
      (∀ F ∈ Fs, kf F ≤ .star) →
      Family.Separate (fs.map Prod.fst) Fs →
      HasKind Δ Ω Γ (.node r fs Fs) (Kind.join (Kind.ofRoot r ++ fs.map k))
  /-- `K-IndAbs` -/
  | ilam : WfSort Δ Ω q → HasKind Δ (.var x q :: Ω) Γ.shift τ κ →
      HasKind Δ Ω Γ (.ilam x q τ) (.all x q κ)
  /-- `K-PrfAbs` (`K-IndAbs` for a proof parameter) -/
  | plam : WfFormula Δ Ω φ → HasKind Δ (.hyp φ :: Ω) Γ τ κ →
      HasKind Δ Ω Γ (.plam φ τ) (.imp φ κ)
  /-- `K-TyAbs` -/
  | tlam : WfKind Δ Ω κ → HasKind Δ Ω ((X, κ) :: Γ) τ ρ →
      HasKind Δ Ω Γ (.tlam X κ τ) (.arrow κ ρ)
  /-- `K-TyApp` -/
  | tapp : HasKind Δ Ω Γ τ (.arrow κ ρ) → HasKind Δ Ω Γ σ κ' → κ' ≤ κ →
      HasKind Δ Ω Γ (.tapp τ σ) ρ
  /-- `K-IndApp`: apply to one atom, then discharge the proof parameters that follow. -/
  | iapp : HasKind Δ Ω Γ τ (.all x q κ) → e.sortIn Δ Ω = some q' → q' ≤ q →
      Discharge Ω (κ.inst e) κ' → HasKind Δ Ω Γ (.iapp τ e) κ'
  /-- `K-Let` -/
  | tlet : HasKind Δ Ω Γ τ κ → HasKind Δ Ω ((X, κ) :: Γ) σ ρ → HasKind Δ Ω Γ (.tlet X τ σ) ρ

/-! ## Schemas -/

/-- `Δ ⊢ ds decls`: the declarations `ds` follow the declarations `Δ`. Each signature is a sort in
the empty sort context and the predicates declared before it. -/
inductive WfDecls : PCtx → PCtx → Prop
  | nil : WfDecls Δ []
  | cons : WfSort Δ [] (.pred S) → WfDecls (Δ ++ [(P, S)]) ds → WfDecls Δ ((P, S) :: ds)

/-- `⊢ Δ`: a well-formed predicate context. -/
def WfPCtx (Δ : PCtx) : Prop := WfDecls [] Δ

/-- `S` is a well-formed schema: its predicate declarations form a well-formed predicate context,
and its body is a type of a subkind of `*` in that context. The body may mention the declared
predicates, but no index or type variables. -/
def IsSchema (S : Schema) : Prop :=
  WfPCtx S.preds ∧ ∃ κ, HasKind S.preds [] [] S.body κ ∧ κ ≤ .star

end SchemaTypes.Surface
