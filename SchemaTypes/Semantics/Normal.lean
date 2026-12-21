import SchemaTypes.Semantics.Types
import SchemaTypes.Surface.Correctness
import SchemaTypes.Semantics.Sorts

/-!
# Normal forms

The body of a schema has a kind of at most `*`, mentions no free type or index variable, and its
type definitions are not recursive. Evaluating its type variables, applications, abstractions and
type definitions therefore leaves a *first-order* tree, built only from node types (with
dictionaries, records and refinements as special cases). `NTy` is the type of these trees, so the
shape is guaranteed by the type.

## Variables in a normal form

The only index variables left in a normal form are the keys of the enclosing key families
(dictionaries), and the string at the root of a node. They are numbered by *level*, from the root:
`NAtom.key 0` is the key of the outermost family on the path, and the key of a family, or the root
string of a node, at depth `d` (below `d` families) is `NAtom.key d`. The declared predicates are the only predicates: every predicate
variable has been instantiated by one. A guard is therefore an `NApp`, a declared predicate applied
to keys and literals.

## Provenance

Each node records `src`, the type definitions it was *written in*, outermost
first: `["Customer"]` for a dictionary in the body of `type Customer = …`. Provenance is lexical: a
type passed as an argument keeps the provenance of the place where it was written. Messages about a
normal form use it to point back at the source.

## The normalizer

`nf` evaluates a type with environments, as the semantics does (`Ty.Mem`): an index variable
denotes an `SVal` (a declared predicate, a key, or a literal), and a type variable a closure. It
never substitutes. When an index abstraction is applied, `nf` checks that the argument lies in the
sort of the parameter (`argOk`), because the semantics requires it, and the normal form no longer
contains the abstraction. For a string sort, the key sort of the argument must be a subsort. For a
predicate sort, each requirement of the parameter's signature must be a requirement of the declared
predicate passed. The kind checker ensures both.

## Correctness

`nf_iff`: if `nf` succeeds, a database belongs to the type exactly when it belongs to the normal
form. `Schema.conforms_iff` specializes it to schemas. So `NTy.Mem` may replace `Ty.Mem` in any
proof, and the observability check (`SchemaTypes.Surface.Obs`) works on normal forms only.
-/

namespace SchemaTypes.Surface

/-! ## Normal forms -/

/-- A string in a normal form: the key at a level, a literal, or a field of a string
(`Atom.proj`). -/
inductive NAtom where
  | key (ℓ : Nat)
  | lit (s : String)
  | proj (a : NAtom) (before : List Char) (after : Option Char)
  deriving DecidableEq, Repr, Inhabited

/-- A declared predicate applied to strings. -/
structure NApp where
  pred : Nat
  args : List NAtom
  deriving DecidableEq, Repr, Inhabited

/-- A clause of a root (`Clause`), normalized. The variable of a branch has been replaced by the
string `a` that it stands for, so the branches bind nothing; its name is a hint for the printer. -/
inductive NClause where
  | holds (a : NApp)
  | cases (a : NAtom) (branches : List (Branch NClause))
  deriving Repr, Inhabited

/-- Normal forms: first-order types, all node types. The string at the root, and the key of a key
family, are at the level `d` of the number of key families above the node; a root satisfies every
clause of its list (none for `true`). -/
inductive NTy where
  | node (root : Option (Root (List NClause))) (fields : List (String × NTy))
      (fams : List (Family NApp NTy)) (src : List String)
  deriving Repr, Inhabited

/-- A dictionary: a node with only one key family. -/
@[match_pattern, reducible] def NTy.dict (x : String) (c : StrSort) (mode : DictMode)
    (guards : List NApp) (body : NTy) (src : List String) : NTy :=
  .node none [] [⟨x, c, mode, guards, body⟩] src

/-- A record: a node with only fields. -/
@[match_pattern, reducible] def NTy.record (fields : List (String × NTy)) (src : List String) :
    NTy :=
  .node none fields [] src

/-- A refinement: a node with only a required root. -/
@[match_pattern, reducible] def NTy.refine (x : String) (c : StrSort) (ψs : List NClause)
    (src : List String) : NTy :=
  .node (some ⟨x, c, ψs, true⟩) [] [] src

/-! ## Semantics -/

/-- The string of an atom, given the keys of the enclosing dictionaries. -/
def NAtom.str (keys : List String) : NAtom → String
  | .key ℓ => keys.getD ℓ ""
  | .lit s => s
  | .proj a before after => projStr before after (a.str keys)

/-- `P(a₁, …, aₙ)` holds of the keys. -/
def NApp.Holds (ρ : Interp) (keys : List String) (a : NApp) : Prop :=
  ρ.get a.pred (a.args.map (NAtom.str keys))

mutual
/-- The normalized clause holds of the keys. The definition follows `Clause.Holds`. -/
def NClause.Holds (ρ : Interp) (keys : List String) : NClause → Prop
  | .holds a => a.Holds ρ keys
  | .cases a bs => NClause.HoldBranches ρ keys (a.str keys) bs
def NClause.HoldAll (ρ : Interp) (keys : List String) : List NClause → Prop
  | [] => True
  | ψ :: ψs => ψ.Holds ρ keys ∧ NClause.HoldAll ρ keys ψs
def NClause.HoldBranches (ρ : Interp) (keys : List String) (s : String) :
    List (Branch NClause) → Prop
  | [] => True
  | ⟨_, c, ψs⟩ :: bs =>
    (c.Admits s → NClause.HoldAll ρ keys ψs) ∧ NClause.HoldBranches ρ keys s bs
end

@[simp] theorem NClause.holdAll_iff {ρ : Interp} {keys : List String} : ∀ {ψs : List NClause},
    NClause.HoldAll ρ keys ψs ↔ ∀ ψ ∈ ψs, ψ.Holds ρ keys
  | [] => by simp [NClause.HoldAll]
  | _ :: ψs => by simp [NClause.HoldAll, NClause.holdAll_iff (ψs := ψs)]

@[simp] theorem NClause.holdBranches_iff {ρ : Interp} {keys : List String} {s : String} :
    ∀ {bs : List (Branch NClause)}, NClause.HoldBranches ρ keys s bs ↔
      ∀ b ∈ bs, b.c.Admits s → ∀ ψ ∈ b.body, ψ.Holds ρ keys
  | [] => by simp [NClause.HoldBranches]
  | _ :: bs => by simp [NClause.HoldBranches, NClause.holdBranches_iff (bs := bs)]

@[simp] theorem NClause.holds_holds {ρ : Interp} {keys : List String} {a : NApp} :
    (NClause.holds a).Holds ρ keys ↔ a.Holds ρ keys := by simp [NClause.Holds]
@[simp] theorem NClause.holds_cases {ρ : Interp} {keys : List String} {a : NAtom}
    {bs : List (Branch NClause)} : (NClause.cases a bs).Holds ρ keys ↔
      ∀ b ∈ bs, b.c.Admits (a.str keys) → ∀ ψ ∈ b.body, ψ.Holds ρ keys := by simp [NClause.Holds]

/-- `I ∈ ⟦N⟧_{ρ,keys}`: the clause of `Ty.Mem` for node types. -/
inductive NTy.Mem (ρ : Interp) : List String → NTy → Instance → Prop
  | node {keys r fs Fs src I} :
      Root.Sem (fun s φ => ∀ a ∈ φ, a.Holds ρ (keys ++ [s])) r (I []) →
      (∀ t, (I.sub t).Nonempty → t ∈ fs.map Prod.fst ∨
        ∃ F ∈ Fs, t ≠ "" ∧ F.c.Admits t ∧ ∀ a ∈ F.guards, a.Holds ρ (keys ++ [t])) →
      (∀ f ∈ fs, NTy.Mem ρ keys f.2 (I.sub f.1)) →
      (∀ F ∈ Fs, ∀ t, F.c.Admits t → (∀ a ∈ F.guards, a.Holds ρ (keys ++ [t])) →
        F.mode.Covers I t → NTy.Mem ρ (keys ++ [t]) F.body (I.sub t)) →
      NTy.Mem ρ keys (.node r fs Fs src) I

namespace NTy.Mem

variable {ρ : Interp} {keys : List String} {I : Instance}

@[simp] theorem node_iff {r fs Fs src} :
    NTy.Mem ρ keys (.node r fs Fs src) I ↔
      Root.Sem (fun s φ => ∀ a ∈ φ, a.Holds ρ (keys ++ [s])) r (I []) ∧
      (∀ t, (I.sub t).Nonempty → t ∈ fs.map Prod.fst ∨
        ∃ F ∈ Fs, t ≠ "" ∧ F.c.Admits t ∧ ∀ a ∈ F.guards, a.Holds ρ (keys ++ [t])) ∧
      (∀ f ∈ fs, NTy.Mem ρ keys f.2 (I.sub f.1)) ∧
      (∀ F ∈ Fs, ∀ t, F.c.Admits t → (∀ a ∈ F.guards, a.Holds ρ (keys ++ [t])) →
        F.mode.Covers I t → NTy.Mem ρ (keys ++ [t]) F.body (I.sub t)) := by
  constructor
  · intro h; cases h with | node h₁ h₂ h₃ h₄ => exact ⟨h₁, h₂, h₃, h₄⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩; exact .node h₁ h₂ h₃ h₄

/-! The derived forms unfold to the clauses of the separate type formers they replace. -/

@[simp high] theorem dict_iff {x c m gs b src} :
    NTy.Mem ρ keys (.dict x c m gs b src) I ↔
      I [] = none ∧
      (∀ t, (I.sub t).Nonempty → t ≠ "" ∧ c.Admits t ∧ ∀ a ∈ gs, a.Holds ρ (keys ++ [t])) ∧
      (∀ t, c.Admits t → (∀ a ∈ gs, a.Holds ρ (keys ++ [t])) → m.Covers I t →
        NTy.Mem ρ (keys ++ [t]) b (I.sub t)) := by
  simp [node_iff]

@[simp high] theorem record_iff {fs src} :
    NTy.Mem ρ keys (.record fs src) I ↔
      I [] = none ∧ (∀ t, (I.sub t).Nonempty → t ∈ fs.map Prod.fst) ∧
      ∀ f ∈ fs, NTy.Mem ρ keys f.2 (I.sub f.1) := by
  simp [node_iff]

@[simp high] theorem refine_iff {x c ψs src} :
    NTy.Mem ρ keys (.refine x c ψs src) I ↔
      ∃ s, I = Instance.leaf s ∧ c.Admits s ∧ ∀ ψ ∈ ψs, ψ.Holds ρ (keys ++ [s]) := by
  have hk : (∀ t, (I.sub t).Nonempty → t ∈ ([] : List (String × NTy)).map Prod.fst ∨
      ∃ F ∈ ([] : List (Family NApp NTy)), t ≠ "" ∧ F.c.Admits t ∧
        ∀ a ∈ F.guards, a.Holds ρ (keys ++ [t])) ↔ ∀ t, ¬ (I.sub t).Nonempty := by simp
  rw [node_iff, hk]
  simp only [Instance.eq_leaf_iff, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  constructor
  · rintro ⟨h₁, h₂⟩
    cases h : I [] with
    | none => simp [h] at h₁
    | some s => simp only [h, Root.sem_some_some] at h₁; exact ⟨s, ⟨rfl, h₂⟩, h₁⟩
  · rintro ⟨s, ⟨h₁, h₂⟩, h₃⟩; simp only [h₁, Root.sem_some_some]; exact ⟨h₃, h₂⟩

end NTy.Mem

@[simp] theorem NAtom.str_key (keys : List String) (ℓ : Nat) :
    (NAtom.key ℓ).str keys = keys.getD ℓ "" := rfl
@[simp] theorem NAtom.str_lit (keys : List String) (s : String) : (NAtom.lit s).str keys = s := rfl
@[simp] theorem NAtom.str_proj (keys : List String) (a : NAtom) (b : List Char) (f : Option Char) :
    (NAtom.proj a b f).str keys = projStr b f (a.str keys) := rfl
@[simp] theorem NApp.holds_mk (ρ : Interp) (keys : List String) (i : Nat) (args : List NAtom) :
    NApp.Holds ρ keys ⟨i, args⟩ ↔ ρ.get i (args.map (NAtom.str keys)) := Iff.rfl

/-! ## Symbolic values and closures -/

/-- The value of an index variable during normalization: a declared predicate, or a string. -/
inductive SVal where
  | pred (i : Nat)
  | str (a : NAtom)
  deriving DecidableEq, Repr

/-- The definition of a type variable, with its environments and its provenance. -/
inductive NClosure where
  | mk (ty : Ty) (env : List SVal) (tenv : List NClosure) (src : List String)

/-- An argument waiting for an abstraction. -/
inductive NArg where
  | idx (v : SVal)
  | ty (c : NClosure)

section Den

variable (ρ : Interp) (keys : List String)

/-- The value of a symbolic value, given the keys of the enclosing dictionaries. -/
def SVal.den : SVal → Val
  | .pred i => .rel (ρ.get i)
  | .str a => .str (a.str keys)

mutual
def NClosure.den : NClosure → Closure
  | .mk τ σ δ _ => .mk τ (σ.map (SVal.den ρ keys)) (NClosure.denList δ)
def NClosure.denList : List NClosure → List Closure
  | [] => []
  | c :: cs => NClosure.den c :: NClosure.denList cs
end

def NArg.den : NArg → Arg
  | .idx v => .idx (v.den ρ keys)
  | .ty c => .ty (c.den ρ keys)

theorem NClosure.denList_getElem? : ∀ (δ : List NClosure) (X : Nat),
    (NClosure.denList ρ keys δ)[X]? = (δ[X]?).map (NClosure.den ρ keys)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: δ, X + 1 => by simp [NClosure.denList, NClosure.denList_getElem? δ X]

end Den

/-! ### Scoping

The levels in an environment are those of the dictionaries already entered. So extending the keys
with the key of a new dictionary does not change the value of anything in the environment. -/

def NAtom.Scoped (d : Nat) : NAtom → Prop
  | .key ℓ => ℓ < d
  | .lit _ => True
  | .proj a _ _ => a.Scoped d

def SVal.Scoped (d : Nat) : SVal → Prop
  | .str a => a.Scoped d
  | .pred _ => True

mutual
def NClosure.Scoped (d : Nat) : NClosure → Prop
  | .mk _ σ δ _ => (∀ v ∈ σ, v.Scoped d) ∧ NClosure.ScopedList d δ
def NClosure.ScopedList (d : Nat) : List NClosure → Prop
  | [] => True
  | c :: cs => c.Scoped d ∧ NClosure.ScopedList d cs
end

def NArg.Scoped (d : Nat) : NArg → Prop
  | .idx v => v.Scoped d
  | .ty c => c.Scoped d

theorem NAtom.Scoped.mono {d d' : Nat} (h : d ≤ d') : ∀ {a : NAtom}, a.Scoped d → a.Scoped d'
  | .key ℓ, ha => by simp only [NAtom.Scoped] at ha ⊢; omega
  | .lit _, _ => trivial
  | .proj a _ _, ha => NAtom.Scoped.mono (a := a) h ha

theorem SVal.Scoped.mono {d d' : Nat} (h : d ≤ d') : ∀ {v : SVal}, v.Scoped d → v.Scoped d'
  | .str _, hv => NAtom.Scoped.mono h hv
  | .pred _, _ => trivial

mutual
theorem NClosure.Scoped.mono {d d' : Nat} (h : d ≤ d') : ∀ {c : NClosure}, c.Scoped d → c.Scoped d'
  | .mk _ _ _ _, ⟨hσ, hδ⟩ => ⟨fun v hv => (hσ v hv).mono h, NClosure.ScopedList.mono h hδ⟩
theorem NClosure.ScopedList.mono {d d' : Nat} (h : d ≤ d') :
    ∀ {δ : List NClosure}, NClosure.ScopedList d δ → NClosure.ScopedList d' δ
  | [], _ => trivial
  | _ :: _, ⟨hc, hcs⟩ => ⟨hc.mono h, NClosure.ScopedList.mono h hcs⟩
end

theorem NClosure.ScopedList.get {d : Nat} : ∀ {δ : List NClosure} {X : Nat} {c : NClosure},
    NClosure.ScopedList d δ → δ[X]? = some c → c.Scoped d
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, ⟨hc, _⟩, h => by simp at h; exact h ▸ hc
  | _ :: _, X + 1, _, ⟨_, hcs⟩, h => NClosure.ScopedList.get hcs (by simpa using h)

section Stable

variable {ρ : Interp} {keys : List String}

theorem NAtom.str_append {d : Nat} (hd : keys.length = d) (ext : List String) :
    ∀ {a : NAtom}, a.Scoped d → a.str (keys ++ ext) = a.str keys
  | .key ℓ, ha => by
    simp only [NAtom.Scoped] at ha
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show ℓ < keys.length by omega)]
  | .lit _, _ => rfl
  | .proj a _ _, ha => by simp only [NAtom.str_proj, NAtom.str_append hd ext (a := a) ha]

theorem SVal.den_append {d : Nat} (hd : keys.length = d) (ext : List String) :
    ∀ {v : SVal}, v.Scoped d → v.den ρ (keys ++ ext) = v.den ρ keys
  | .str a, hv => by simp only [SVal.den, NAtom.str_append hd ext (a := a) hv]
  | .pred _, _ => rfl

theorem SVal.map_den_append {d : Nat} (hd : keys.length = d) (ext : List String) {σ : List SVal}
    (h : ∀ v ∈ σ, v.Scoped d) : σ.map (SVal.den ρ (keys ++ ext)) = σ.map (SVal.den ρ keys) :=
  List.map_congr_left fun v hv => SVal.den_append hd ext (h v hv)

mutual
theorem NClosure.den_append {d : Nat} (hd : keys.length = d) (ext : List String) :
    ∀ {c : NClosure}, c.Scoped d → c.den ρ (keys ++ ext) = c.den ρ keys
  | .mk τ σ δ _, ⟨hσ, hδ⟩ => by
    simp only [NClosure.den, SVal.map_den_append hd ext hσ, NClosure.denList_append hd ext hδ]
theorem NClosure.denList_append {d : Nat} (hd : keys.length = d) (ext : List String) :
    ∀ {δ : List NClosure}, NClosure.ScopedList d δ →
      NClosure.denList ρ (keys ++ ext) δ = NClosure.denList ρ keys δ
  | [], _ => rfl
  | _ :: _, ⟨hc, hcs⟩ => by
    simp only [NClosure.denList, NClosure.den_append hd ext hc, NClosure.denList_append hd ext hcs]
end

end Stable

/-! ## Resolving atoms and formulas -/

/-- The symbolic value of an atom. -/
def resolveAtom (σ : List SVal) : Atom → Option SVal
  | .var i => σ[i]?
  | .glob i => some (.pred i)
  | .lit s => some (.str (.lit s))
  | .proj e before after =>
    match resolveAtom σ e with
    | some (.str a) => some (.str (.proj a before after))
    | _ => none

/-- The strings of a list of atoms, if they all denote strings. -/
def resolveArgs (σ : List SVal) : List Atom → Option (List NAtom)
  | [] => some []
  | e :: es =>
    match resolveAtom σ e, resolveArgs σ es with
    | some (.str a), some as => some (a :: as)
    | _, _ => none

/-- The normal form of a predicate application: its head must be a declared predicate, and its
arguments strings. -/
def resolveApp (σ : List SVal) (α : PredApp) : Option NApp :=
  match resolveAtom σ α.head, resolveArgs σ α.args with
  | some (.pred i), some as => some ⟨i, as⟩
  | _, _ => none

/-- The normal forms of a list of formulas. `true` is dropped. -/
def resolveFormulas (σ : List SVal) : List Formula → Option (List NApp)
  | [] => some []
  | .true :: φs => resolveFormulas σ φs
  | .app α :: φs =>
    match resolveApp σ α, resolveFormulas σ φs with
    | some a, some as => some (a :: as)
    | _, _ => none

mutual
/-- The normal forms of a list of clauses. `true` is dropped. In a branch of a `case`, the
variable denotes the string that the `case` is about. -/
def resolveClauses (σ : List SVal) : List Clause → Option (List NClause)
  | [] => some []
  | ψ :: ψs =>
    match resolveClause σ ψ, resolveClauses σ ψs with
    | some as, some bs => some (as ++ bs)
    | _, _ => none
/-- The normal form of a clause, as a list: empty for `true`. -/
def resolveClause (σ : List SVal) : Clause → Option (List NClause)
  | .holds .true => some []
  | .holds (.app α) => (resolveApp σ α).map fun a => [.holds a]
  | .cases e bs =>
    match resolveAtom σ e with
    | some (.str a) => (resolveBranches σ a bs).map fun bs' => [.cases a bs']
    | _ => none
def resolveBranches (σ : List SVal) (a : NAtom) :
    List (Branch Clause) → Option (List (Branch NClause))
  | [] => some []
  | ⟨x, c, ψs⟩ :: bs =>
    match resolveClauses (.str a :: σ) ψs, resolveBranches σ a bs with
    | some ψs', some bs' => some (⟨x, c, ψs'⟩ :: bs')
    | _, _ => none
end

section Resolve

variable {ρ : Interp} {keys : List String}

theorem resolveAtom_val {σ : List SVal} {e : Atom} {v : SVal} (h : resolveAtom σ e = some v) :
    e.val ρ (σ.map (SVal.den ρ keys)) = some (v.den ρ keys) := by
  induction e generalizing v with
  | proj e b a ih =>
    simp only [resolveAtom] at h
    split at h
    · rename_i x hx
      simp only [Option.some.injEq] at h; subst h
      simp [ih hx, SVal.den]
    · simp at h
  | var i => simp only [resolveAtom] at h; simp [Atom.val, h]
  | glob j => simp only [resolveAtom, Option.some.injEq] at h; subst h; rfl
  | lit s => simp only [resolveAtom, Option.some.injEq] at h; subst h; rfl

theorem resolveAtom_scoped {d : Nat} {σ : List SVal} (hσ : ∀ v ∈ σ, v.Scoped d) {e : Atom}
    {v : SVal} (h : resolveAtom σ e = some v) : v.Scoped d := by
  induction e generalizing v with
  | proj e b a ih =>
    simp only [resolveAtom] at h
    split at h
    · rename_i x hx
      simp only [Option.some.injEq] at h; subst h
      have hx' : SVal.Scoped d (.str x) := ih hx
      exact hx'
    · simp at h
  | var i => exact hσ v (List.mem_of_getElem? h)
  | glob j => simp only [resolveAtom, Option.some.injEq] at h; subst h; trivial
  | lit s => simp only [resolveAtom, Option.some.injEq] at h; subst h; trivial

theorem resolveArgs_strs {σ : List SVal} : ∀ {es : List Atom} {as : List NAtom},
    resolveArgs σ es = some as →
    Atom.strs ρ (σ.map (SVal.den ρ keys)) es = some (as.map (NAtom.str keys))
  | [], as, h => by simp only [resolveArgs, Option.some.injEq] at h; subst h; rfl
  | e :: es, as, h => by
    simp only [resolveArgs] at h
    split at h
    · rename_i a as' he hes
      simp only [Option.some.injEq] at h; subst h
      simp only [Atom.strs_cons, resolveAtom_val he, resolveArgs_strs hes, SVal.den, List.map_cons]
    · simp at h

theorem resolveApp_holds {σ : List SVal} {α : PredApp} {a : NApp} (h : resolveApp σ α = some a) :
    α.Holds ρ (σ.map (SVal.den ρ keys)) ↔ a.Holds ρ keys := by
  obtain ⟨hd, args⟩ := α
  simp only [resolveApp] at h
  split at h
  · rename_i i as hv has
    simp only [Option.some.injEq] at h; subst h
    simp only [PredApp.Holds, resolveAtom_val hv, resolveArgs_strs has, SVal.den, NApp.Holds]
  · simp at h

theorem resolveFormulas_holds {σ : List SVal} : ∀ {φs : List Formula} {as : List NApp},
    resolveFormulas σ φs = some as →
    ((∀ φ ∈ φs, φ.Holds ρ (σ.map (SVal.den ρ keys))) ↔ ∀ a ∈ as, a.Holds ρ keys)
  | [], as, h => by simp only [resolveFormulas, Option.some.injEq] at h; subst h; simp
  | .true :: φs, as, h => by
    simp only [resolveFormulas] at h
    simp [resolveFormulas_holds h]
  | .app α :: φs, as, h => by
    simp only [resolveFormulas] at h
    split at h
    · rename_i a as' ha has
      simp only [Option.some.injEq] at h; subst h
      simp [resolveApp_holds ha, resolveFormulas_holds has]
    · simp at h

mutual
theorem resolveClauses_holds {σ : List SVal} : ∀ {ψs : List Clause} {as : List NClause},
    resolveClauses σ ψs = some as →
    ((∀ ψ ∈ ψs, ψ.Holds ρ (σ.map (SVal.den ρ keys))) ↔ ∀ a ∈ as, a.Holds ρ keys)
  | [], as, h => by simp only [resolveClauses, Option.some.injEq] at h; subst h; simp
  | ψ :: ψs, as, h => by
    simp only [resolveClauses] at h
    split at h
    · rename_i as₁ as₂ h₁ h₂
      simp only [Option.some.injEq] at h; subst h
      simp only [List.forall_mem_cons, List.forall_mem_append, resolveClause_holds h₁,
        resolveClauses_holds h₂]
    · simp at h
theorem resolveClause_holds {σ : List SVal} : ∀ {ψ : Clause} {as : List NClause},
    resolveClause σ ψ = some as →
    (ψ.Holds ρ (σ.map (SVal.den ρ keys)) ↔ ∀ a ∈ as, a.Holds ρ keys)
  | .holds .true, as, h => by
    simp only [resolveClause, Option.some.injEq] at h; subst h; simp
  | .holds (.app α), as, h => by
    simp only [resolveClause, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [resolveApp_holds ha]
  | .cases e bs, as, h => by
    simp only [resolveClause] at h
    split at h
    · rename_i a ha
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨bs', hbs, rfl⟩ := h
      have := resolveBranches_holds hbs
      simp only [Clause.Holds, resolveAtom_val ha, SVal.den, List.mem_singleton, forall_eq,
        NClause.Holds, this]
    · simp at h
theorem resolveBranches_holds {σ : List SVal} {a : NAtom} :
    ∀ {bs : List (Branch Clause)} {bs' : List (Branch NClause)}, resolveBranches σ a bs = some bs' →
    (Clause.HoldBranches ρ (σ.map (SVal.den ρ keys)) (a.str keys) bs ↔
      NClause.HoldBranches ρ keys (a.str keys) bs')
  | [], bs', h => by
    simp only [resolveBranches, Option.some.injEq] at h; subst h
    simp [Clause.HoldBranches, NClause.HoldBranches]
  | ⟨x, c, ψs⟩ :: bs, bs', h => by
    simp only [resolveBranches] at h
    split at h
    · rename_i ψs' bs'' h₁ h₂
      simp only [Option.some.injEq] at h; subst h
      have h₁ := resolveClauses_holds h₁
      simp only [List.map_cons, SVal.den] at h₁
      simp only [Clause.HoldBranches, NClause.HoldBranches, Clause.holdAll_iff,
        NClause.holdAll_iff, h₁, resolveBranches_holds h₂]
    · simp at h
end

end Resolve

/-! ## Checking arguments -/

/-- The sort of the string `a`, if the keys lie in the sorts `ks`. -/
def NAtom.sortIn (ks : List StrSort) : NAtom → Option StrSort
  | .key ℓ => if ℓ < ks.length then some (ks.getD ℓ .str) else none
  | .lit s => some (.lit s)
  | .proj a before after => (a.sortIn ks).bind (·.proj before after)

/-- The string `a` lies in the sort `c`, if the keys lie in the sorts `ks`. -/
def admitsAt (ks : List StrSort) (a : NAtom) (c : StrSort) : Bool :=
  match a.sortIn ks with
  | some d => StrSort.le d c
  | none => false

/-- The environment of the requirements of a signature with `n` formals, at depth `d`: the formals
are the keys `d, …, d + n - 1`, beyond those of the enclosing dictionaries. -/
def formalEnv (d n : Nat) : List SVal := (List.range n).map fun m => .str (.key (d + m))

/-- The argument `v` lies in the sort `q`. A string must lie in the string sort. A declared
predicate must have every requirement of the signature as one of its own, instantiated with the
same formals, and its functional dependencies must derive those of the signature. The kind checker
ensures all three (rules `Q-Pred` and `C-*`). -/
def argOk (Δ : PCtx) (ks : List StrSort) (σ : List SVal) : IdxSort → SVal → Bool
  | .str c, .str a => admitsAt ks a c
  | .pred S, .pred i =>
    match Δ.sig? i with
    | some sig =>
      let env := formalEnv ks.length S.arity
      let own := sig.reqs.filterMap (resolveApp env)
      (S.reqs.all fun r =>
        match resolveApp (env ++ σ) r with
        | some a => own.contains a
        | none => false) &&
      S.fds.all (FunDep.derives sig.fds)
    | none => false
  | _, _ => false

/-! ## The normalizer -/

/-- The normal form of the root of a node type. `σ'` is the environment extended with the string at
the root. -/
def nfRoot (σ' : List SVal) : Option (Root (List Clause)) → Option (Option (Root (List NClause)))
  | none => some none
  | some ⟨x, c, ψs, b⟩ => (resolveClauses σ' ψs).map fun ψs => some ⟨x, c, ψs, b⟩

/-- Normalize `τ`, applied to `args`, at the depth `ks.length` (the sorts of the keys of the
enclosing dictionaries). `σ` and `δ` are the environments, and `src` the provenance of `τ`. -/
def nf (Δ : PCtx) : Nat → List StrSort → List SVal → List NClosure → List String → Ty →
    List NArg → Option NTy
  | 0, _, _, _, _, _, _ => none
  | n + 1, ks, σ, δ, src, τ, args =>
    match τ, args with
    | .var X, args =>
      match δ[X]? with
      | some (.mk τ' σ' δ' src') => nf Δ n ks σ' δ' src' τ' args
      | none => none
    | .tapp τ' s, args => nf Δ n ks σ δ src τ' (.ty (.mk s σ δ src) :: args)
    | .iapp τ' e, args =>
      match resolveAtom σ e with
      | some v => nf Δ n ks σ δ src τ' (.idx v :: args)
      | none => none
    | .tlet X τ' s, args => nf Δ n ks σ (.mk τ' σ δ (src ++ [X]) :: δ) src s args
    | .plam _ τ', args => nf Δ n ks σ δ src τ' args
    | .ilam _ q τ', .idx v :: args =>
      if argOk Δ ks σ q v then nf Δ n ks (v :: σ) δ src τ' args else none
    | .tlam _ _ τ', .ty c :: args => nf Δ n ks σ (c :: δ) src τ' args
    | .node r fs Fs, [] => do
      let σ' := SVal.str (.key ks.length) :: σ
      let r' ← nfRoot σ' r
      let fs' ← fs.mapM fun f => (nf Δ n ks σ δ src f.2 []).map (f.1, ·)
      let Fs' ← Fs.mapM fun F => (resolveFormulas σ' F.guards).bind fun gs' =>
        (nf Δ n (ks ++ [F.c]) σ' δ src F.body []).map fun b' => ⟨F.x, F.c, F.mode, gs', b'⟩
      pure (.node r' fs' Fs' src)
    | _, _ => none

/-- The default number of evaluation steps. -/
def defaultFuel : Nat := 10000

/-- The normal form of the body of a schema. -/
def Schema.normalize (S : Schema) (fuel : Nat := defaultFuel) : Option NTy :=
  nf S.preds fuel [] [] [] [] S.body []

/-! ## Correctness -/

theorem mapM_some {f : α → Option β} : ∀ {l : List α} {l' : List β},
    l.mapM f = some l' → Forall₂ (fun a b => f a = some b) l l'
  | [], l', h => by simp at h; subst h; exact .nil
  | a :: l, l', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons hb (mapM_some hbs)

theorem forall₂_forall_iff {R : α → β → Prop} {P : α → Prop} {Q : β → Prop}
    (hPQ : ∀ a b, R a b → (P a ↔ Q b)) : ∀ {l : List α} {l' : List β}, Forall₂ R l l' →
    ((∀ a ∈ l, P a) ↔ ∀ b ∈ l', Q b)
  | [], [], .nil => by simp
  | _ :: _, _ :: _, .cons h hs => by simp [hPQ _ _ h, forall₂_forall_iff hPQ hs]

theorem forall₂_exists_iff {R : α → β → Prop} {P : α → Prop} {Q : β → Prop}
    (hPQ : ∀ a b, R a b → (P a ↔ Q b)) : ∀ {l : List α} {l' : List β}, Forall₂ R l l' →
    ((∃ a ∈ l, P a) ↔ ∃ b ∈ l', Q b)
  | [], [], .nil => by simp
  | _ :: _, _ :: _, .cons h hs => by simp [hPQ _ _ h, forall₂_exists_iff hPQ hs]

theorem forall₂_map_fst {R : (String × α) → (String × β) → Prop}
    (h₁ : ∀ a b, R a b → a.1 = b.1) : ∀ {l : List (String × α)} {l' : List (String × β)},
    Forall₂ R l l' → l.map Prod.fst = l'.map Prod.fst
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by simp [h₁ _ _ h, forall₂_map_fst h₁ hs]

theorem le_admits {c d : StrSort} {t : String} (h : StrSort.le c d = true) (ht : c.Admits t) :
    d.Admits t :=
  (StrSort.le_iff.mp h).admits ht

theorem forall₂_getD : ∀ {ts : List String} {cs : List StrSort} {m : Nat},
    Forall₂ (fun s c => StrSort.Admits c s) ts cs → m < ts.length →
    (cs.getD m .str).Admits (ts.getD m "")
  | [], [], _, _, h => by simp at h
  | t :: ts, c :: cs, 0, h, _ => by cases h; simpa
  | t :: ts, c :: cs, m + 1, h, hm => by
    cases h with
    | cons _ h => simpa using forall₂_getD h (by simpa using hm)

theorem forall₂_length : ∀ {ts : List String} {cs : List StrSort},
    Forall₂ (fun s c => StrSort.Admits c s) ts cs → ts.length = cs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by cases h with | cons _ h => simp [forall₂_length h]

theorem forall₂_append_single {ts : List String} {cs : List StrSort} {t : String} {c : StrSort}
    (h : Forall₂ (fun s c => StrSort.Admits c s) ts cs) (ht : c.Admits t) :
    Forall₂ (fun s c => StrSort.Admits c s) (ts ++ [t]) (cs ++ [c]) := by
  induction h with
  | nil => exact .cons ht .nil
  | cons h₁ _ ih => exact .cons h₁ ih

section Correct

variable {Δ : PCtx} {ρ : Interp}

theorem formalEnv_den {keys ts : List String} {d n : Nat} (hd : keys.length = d)
    (hn : ts.length = n) : (formalEnv d n).map (SVal.den ρ (keys ++ ts)) = ts.map Val.str := by
  subst hd hn
  apply List.ext_getElem (by simp [formalEnv])
  intro j h₁ h₂
  simp only [formalEnv, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply,
    SVal.den, NAtom.str, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  simp [List.getElem?_eq_getElem (by simpa using h₂)]

theorem NAtom.sortIn_sound {ks : List StrSort} {keys : List String}
    (hk : Forall₂ (fun s c => StrSort.Admits c s) keys ks) {a : NAtom} :
    ∀ {c : StrSort}, a.sortIn ks = some c → c.Admits (a.str keys) := by
  induction a with
  | key ℓ =>
    intro c h
    simp only [NAtom.sortIn] at h
    split at h
    · rename_i hℓ
      simp only [Option.some.injEq] at h; subst h
      have hl := forall₂_length hk
      exact forall₂_getD hk (by omega)
    · simp at h
  | lit s =>
    intro c h
    simp only [NAtom.sortIn, Option.some.injEq] at h; subst h
    exact (StrSort.admits_lit s s).mpr rfl
  | proj a b f ih =>
    intro c h
    simp only [NAtom.sortIn, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, hc⟩ := h
    exact StrSort.proj_admits hc (ih hd)

theorem admitsAt_sound {ks : List StrSort} {keys : List String}
    (hk : Forall₂ (fun s c => StrSort.Admits c s) keys ks) {a : NAtom} {c : StrSort}
    (h : admitsAt ks a c = true) : c.Admits (a.str keys) := by
  simp only [admitsAt] at h
  split at h
  · rename_i d hd
    exact le_admits h (NAtom.sortIn_sound hk hd)
  · simp at h

/-- An argument that `argOk` accepts lies in the sort of the parameter. -/
theorem argOk_sound (hρ : ρ.Sat Δ) {ks : List StrSort} {keys : List String}
    (hk : Forall₂ (fun s c => StrSort.Admits c s) keys ks) {σ : List SVal}
    (hσ : ∀ v ∈ σ, v.Scoped ks.length) {q : IdxSort} {v : SVal} (h : argOk Δ ks σ q v = true) :
    q.Sem ρ (σ.map (SVal.den ρ keys)) (v.den ρ keys) := by
  have hl := forall₂_length hk
  cases q with
  | str c =>
    cases v with
    | str a => exact admitsAt_sound hk h
    | pred i => simp [argOk] at h
  | pred S =>
    cases v with
    | str a => simp [argOk] at h
    | pred i =>
      simp only [argOk] at h
      split at h
      · rename_i sig hsig
        obtain ⟨P, hP⟩ : ∃ P, Δ[i]? = some (P, sig) := by
          simp only [PCtx.sig?, Option.map_eq_some_iff] at hsig
          obtain ⟨⟨P, sig'⟩, h₁, h₂⟩ := hsig
          exact ⟨P, by simp_all⟩
        obtain ⟨htup, hfun⟩ := (hρ.get hP).2
        simp only [Bool.and_eq_true, List.all_eq_true] at h
        obtain ⟨h, hfd⟩ := h
        simp only [SVal.den, IdxSort.sem_pred_rel]
        refine ⟨?_, fun fd hfd' =>
          (FunDep.derives_sound (hfd fd hfd') hfun).of_dom fun ts hR => (htup ts hR).1⟩
        intro ts hts hR r hr
        have hn : ts.length = S.arity := by
          simpa [PredSig.arity, PredSig.sorts] using forall₂_length hts
        obtain ⟨-, hown⟩ := htup ts hR
        have hr' := h r hr
        split at hr'
        · rename_i a ha
          simp only [List.contains_iff_mem, List.mem_filterMap] at hr'
          obtain ⟨r', hr'mem, hr'a⟩ := hr'
          have e₁ := resolveApp_holds (ρ := ρ) (keys := keys ++ ts) ha
          have e₂ := resolveApp_holds (ρ := ρ) (keys := keys ++ ts) hr'a
          rw [List.map_append, formalEnv_den hl hn, SVal.map_den_append hl ts hσ] at e₁
          rw [formalEnv_den hl hn] at e₂
          exact e₁.mpr (e₂.mp (hown r' hr'mem))
        · simp at hr'
      · simp at h

/-- **Correctness of the normalizer.** If `nf` succeeds, a database belongs to the type exactly when
it belongs to the normal form. -/
theorem nf_iff (hρ : ρ.Sat Δ) : ∀ (n : Nat) (ks : List StrSort) (σ : List SVal)
    (δ : List NClosure) (src : List String) (τ : Ty) (args : List NArg) (N : NTy),
    nf Δ n ks σ δ src τ args = some N →
    ∀ (keys : List String), Forall₂ (fun s c => StrSort.Admits c s) keys ks →
    (∀ v ∈ σ, v.Scoped ks.length) → NClosure.ScopedList ks.length δ →
    (∀ a ∈ args, a.Scoped ks.length) → ∀ (I : Instance),
    (Ty.Mem ρ (σ.map (SVal.den ρ keys)) (NClosure.denList ρ keys δ) τ
        (args.map (NArg.den ρ keys)) I ↔ NTy.Mem ρ keys N I)
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [nf] at h
  | n + 1, ks, σ, δ, src, τ, args, N, h, keys, hk, hσ, hδ, hargs, I => by
    have hl := forall₂_length hk
    cases τ with
    | var X =>
      simp only [nf] at h
      cases hX : δ[X]? with
      | none => simp [hX] at h
      | some c =>
        obtain ⟨τ₁, σ₁, δ₁, src₁⟩ := c
        simp only [hX] at h
        have hc := hδ.get hX
        rw [← nf_iff hρ n _ _ _ _ _ _ _ h keys hk hc.1 hc.2 hargs I]
        simp [Ty.Mem.var_iff, NClosure.denList_getElem?, hX, NClosure.den]
    | tapp τ₁ s =>
      simp only [nf] at h
      rw [← nf_iff hρ n _ _ _ _ _ _ _ h keys hk hσ hδ ?_ I]
      · simp [NArg.den, NClosure.den]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨hσ, hδ⟩
        · exact hargs a ha
    | iapp τ₁ e =>
      simp only [nf] at h
      cases he : resolveAtom σ e with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        rw [← nf_iff hρ n _ _ _ _ _ _ _ h keys hk hσ hδ ?_ I]
        · simp [Ty.Mem.iapp_iff, resolveAtom_val he, NArg.den]
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact resolveAtom_scoped hσ he
          · exact hargs a ha
    | tlet X τ₁ s =>
      simp only [nf] at h
      rw [← nf_iff hρ n _ _ _ _ _ _ _ h keys hk hσ ⟨⟨hσ, hδ⟩, hδ⟩ hargs I]
      simp [NClosure.denList, NClosure.den]
    | plam φ τ₁ =>
      simp only [nf] at h
      rw [← nf_iff hρ n _ _ _ _ _ _ _ h keys hk hσ hδ hargs I]
      simp
    | ilam x q τ₁ =>
      cases args with
      | nil => simp [nf] at h
      | cons a args =>
        cases a with
        | ty c => simp [nf] at h
        | idx v =>
          simp only [nf] at h
          split at h
          · rename_i hok
            have hv : v.Scoped ks.length := hargs _ (List.mem_cons_self ..)
            rw [← nf_iff hρ n _ _ _ _ _ _ _ h keys hk ?_ hδ
              (fun a ha => hargs a (List.mem_cons_of_mem _ ha)) I]
            · simp only [List.map_cons, NArg.den, Ty.Mem.ilam_idx, and_iff_right_iff_imp]
              exact fun _ => argOk_sound hρ hk hσ hok
            · intro w hw
              rcases List.mem_cons.mp hw with rfl | hw
              · exact hv
              · exact hσ w hw
          · simp at h
    | tlam X κ τ₁ =>
      cases args with
      | nil => simp [nf] at h
      | cons a args =>
        cases a with
        | idx v => simp [nf] at h
        | ty c =>
          simp only [nf] at h
          have hc : c.Scoped ks.length := hargs _ (List.mem_cons_self ..)
          rw [← nf_iff hρ n _ _ _ _ _ _ _ h keys hk hσ ⟨hc, hδ⟩
            (fun a ha => hargs a (List.mem_cons_of_mem _ ha)) I]
          simp [NArg.den, NClosure.denList]
    | node r fs Fs =>
      cases args with
      | cons a args => simp [nf] at h
      | nil =>
        simp only [nf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨r', hr, fs', hfs, Fs', hFs, rfl⟩ := h
        have hσ' : ∀ d : StrSort, ∀ v ∈ (SVal.str (.key ks.length) :: σ),
            v.Scoped (ks ++ [d]).length := by
          intro d v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · simp [SVal.Scoped, NAtom.Scoped]
          · exact (hσ v hv).mono (by simp)
        have henv : ∀ t, (SVal.str (.key ks.length) :: σ).map (SVal.den ρ (keys ++ [t])) =
            .str t :: σ.map (SVal.den ρ keys) := by
          intro t
          simp [SVal.den, SVal.map_den_append hl [t] hσ, ← hl]
        -- the root
        have hroot : ∀ v, Root.Sem (fun s φs => ∀ φ ∈ φs, φ.Holds ρ (.str s :: σ.map (SVal.den ρ keys))) r v ↔
            Root.Sem (fun s φs => ∀ a ∈ φs, a.Holds ρ (keys ++ [s])) r' v := by
          cases r with
          | none => simp only [nfRoot, Option.some.injEq] at hr; subst hr; simp
          | some r₀ =>
            obtain ⟨x, c, φs₀, b⟩ := r₀
            simp only [nfRoot, Option.map_eq_some_iff] at hr
            obtain ⟨φs, hφs, rfl⟩ := hr
            intro v
            cases v with
            | none => simp
            | some s =>
              simp only [Root.sem_some_some]
              refine and_congr Iff.rfl ?_
              rw [← henv s, ← resolveClauses_holds hφs]
        -- the fields
        have h₂ := mapM_some hfs
        have hlab : fs.map Prod.fst = fs'.map Prod.fst := by
          refine forall₂_map_fst (fun f f' hf => ?_) h₂
          simp only [Option.map_eq_some_iff] at hf
          obtain ⟨_, _, rfl⟩ := hf; rfl
        -- the key families
        have h₃ := mapM_some hFs
        have hfam : ∀ (F : Family Formula Ty) (F' : Family NApp NTy),
            (resolveFormulas (SVal.str (.key ks.length) :: σ) F.guards).bind (fun gs' =>
              (nf Δ n (ks ++ [F.c]) (SVal.str (.key ks.length) :: σ) δ src F.body []).map
                fun b' => (⟨F.x, F.c, F.mode, gs', b'⟩ : Family NApp NTy)) = some F' →
            F'.c = F.c ∧ F'.mode = F.mode ∧
            (∀ t, (∀ φ ∈ F.guards, φ.Holds ρ (.str t :: σ.map (SVal.den ρ keys))) ↔
              ∀ a ∈ F'.guards, a.Holds ρ (keys ++ [t])) ∧
            nf Δ n (ks ++ [F.c]) (SVal.str (.key ks.length) :: σ) δ src F.body [] =
              some F'.body := by
          intro F F' hF
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hF
          obtain ⟨gs', hgs, b', hb, rfl⟩ := hF
          refine ⟨rfl, rfl, fun t => ?_, hb⟩
          rw [← henv t]; exact resolveFormulas_holds hgs
        simp only [List.map_nil, Ty.Mem.node_nil, NTy.Mem.node_iff, hlab]
        refine and_congr (hroot _) (and_congr ?_ (and_congr ?_ ?_))
        · refine forall_congr' fun t => imp_congr_right fun _ => or_congr Iff.rfl ?_
          refine forall₂_exists_iff (fun F F' hF => ?_) h₃
          obtain ⟨hc, -, hg, -⟩ := hfam F F' hF
          rw [hc, hg t]
        · refine forall₂_forall_iff (fun f f' hf => ?_) h₂
          simp only [Option.map_eq_some_iff] at hf
          obtain ⟨N', hN', rfl⟩ := hf
          exact nf_iff hρ n _ _ _ _ _ _ _ hN' keys hk hσ hδ (by simp) _
        · refine forall₂_forall_iff (fun F F' hF => ?_) h₃
          obtain ⟨hc, hm, hg, hb⟩ := hfam F F' hF
          rw [hc, hm]
          refine forall_congr' fun t => imp_congr_right fun hct => ?_
          rw [hg t]
          refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
          have := nf_iff hρ n _ _ _ _ _ _ _ hb (keys ++ [t]) (forall₂_append_single hk hct)
            (hσ' F.c) (hδ.mono (by simp)) (by simp) (I.sub t)
          rw [← this, henv t, NClosure.denList_append hl [t] hδ]
          simp

/-- **A schema and its normal form have the same members.** -/
theorem _root_.SchemaTypes.Surface.Schema.conforms_iff {S : Schema} {fuel : Nat} {N : NTy}
    (h : S.normalize fuel = some N) (hρ : ρ.Sat S.preds) (I : Instance) :
    S.Conforms ρ I ↔ NTy.Mem ρ [] N I :=
  nf_iff hρ fuel [] [] [] [] S.body [] N h [] .nil (by simp) trivial (by simp) I

end Correct

/-! ## Printing

A normal form is printed in the concrete syntax of types, with the names of the declared predicates
and the name hints of the binders. A binder whose hint is already in scope is renamed with primes.
A node written in a different type definition from its parent is prefixed with a comment naming
the definition, such as `/- in Customer -/`, or `/- in body -/` for the body of the schema. -/

namespace NTy

open Pretty

/-- An atom, with its sort if it is known. `names` are the keys in scope, by level, and `aliases`
the variables of the enclosing branches of `case`s, with the strings that they stand for. -/
def ppAtomSort (names : List Var) (aliases : List (NAtom × Var)) (a : NAtom) :
    String × Option StrSort :=
  match aliases.lookup a with
  | some v => (v.name, v.sort)
  | none =>
    match a with
    | .key ℓ =>
      match names[ℓ]? with
      | some v => (v.name, v.sort)
      | none => (s!"#{ℓ}", none)
    | .lit s => (s.quote, some (.lit s))
    | .proj a before after =>
      let (x, c) := ppAtomSort names aliases a
      ppProj x c before after

def ppAtom (names : List Var) (a : NAtom) (aliases : List (NAtom × Var) := []) : String :=
  (ppAtomSort names aliases a).1

def ppApp (G : List String) (names : List Var) (a : NApp) (aliases : List (NAtom × Var) := []) :
    String :=
  s!"{G.getD a.pred s!"#g{a.pred}"}({", ".intercalate (a.args.map (ppAtom names · aliases))})"

mutual
/-- A clause, printed as `Pretty.ppClause` does. -/
def ppClause (G : List String) (names : List Var) (aliases : List (NAtom × Var)) (last : Bool) :
    NClause → String
  | .holds a => ppApp G names a aliases
  | .cases a bs =>
    let body := s!"case {ppAtom names a aliases} of{ppBranches G names aliases a bs}"
    if last then body else s!"({body})"
def ppClauses (G : List String) (names : List Var) (aliases : List (NAtom × Var)) (last : Bool) :
    List NClause → String
  | [] => "true"
  | [ψ] => ppClause G names aliases last ψ
  | ψ :: ψs => s!"{ppClause G names aliases false ψ}, {ppClauses G names aliases last ψs}"
def ppBranches (G : List String) (names : List Var) (aliases : List (NAtom × Var)) (a : NAtom) :
    List (Branch NClause) → String
  | [] => ""
  | ⟨x, c, ψs⟩ :: bs =>
    let x' := freshName (varNames names ++ aliases.map (·.2.name) ++ G) x
    -- an anonymous branch gives the string no other name
    let aliases' := if x' == "_" then aliases else (a, ⟨x', some c⟩) :: aliases
    ppBranchHead x' c ++ ppClauses G names aliases' false ψs ++ ppBranches G names aliases a bs
end

/-- The comment naming the provenance of a node, if it differs from its parent's. -/
def ppSrc (outer src : List String) : String :=
  if src == outer then ""
  else if src.isEmpty then "/- in body -/ "
  else s!"/- in {".".intercalate src} -/ "

def indent (n : Nat) : String := "".pushn ' ' n

/-- The refinement of a root: its sort, if it has no clause. -/
def ppRoot (G : List String) (names : List Var) (r : Root (List NClause)) : String :=
  if r.φ.isEmpty then ppStrSort r.c
  else
    let x' := freshName (varNames names ++ G) r.x
    s!"\{ {x'} : {ppStrSort r.c} | {ppClauses G (names ++ [⟨x', some r.c⟩]) [] true r.φ} }"

/-- The key part of a key family, `[x : c] guards`, or `ℓ?` for an optional field, and the names of
the keys inside it. -/
def ppFamHead (G : List String) (names : List Var) (x : String) (c : StrSort) (m : DictMode)
    (gs : List NApp) : String × List Var :=
  if let some l := Family.optLabel? ⟨x, c, m, gs, ()⟩ then (ppOptLabel l, names ++ [⟨"_", some c⟩]) else
  let x' := freshName (varNames names ++ G) x
  let ns := names ++ [⟨x', some c⟩]
  let guards := ", ".intercalate (gs.map (ppApp G ns))
  -- as in `Pretty.ppTy`: a total family without guards has the guard `true`
  let head := match m, gs with
    | .subset, [] => ""
    | .subset, _ => " in " ++ guards
    | .total, [] => " true"
    | .total, _ => " " ++ guards
  (s!"[{x'} : {ppStrSort c}]{head}", ns)

/-- The root entry of a node, if it has one. -/
def ppRootEntry (G : List String) (names : List Var) : Option (Root (List NClause)) → List String
  | none => []
  | some r => [s!"{if r.required then "@" else "@?"} : {ppRoot G names r}"]

mutual
/-- Print a normal form. `G` are the names of the declared predicates, `ind` the indentation,
`outer` the provenance of the parent, and `names` the names of the keys, by level. A pure
refinement, a dictionary and a record are printed as before node types; any other node lists its
entries, one per line. -/
def pp (G : List String) (ind : Nat) (outer : List String) (names : List Var) : NTy → String
  | .node (some r) [] [] src =>
    ppSrc outer src ++ if r.required then ppRoot G names r else s!"\{ @? : {ppRoot G names r} }"
  | .node none [] [⟨x, c, m, gs, b⟩] src =>
    let (head, ns) := ppFamHead G names x c m gs
    ppSrc outer src ++ s!"\{ {head} : {pp G ind src ns b} }"
  | .node r fs Fs src =>
    let entries := (ppRootEntry G names r).map (indent (ind + 2) ++ ·) ++
      ppFields G (ind + 2) src names fs ++ ppFams G (ind + 2) src names Fs
    ppSrc outer src ++ "{\n" ++ ",\n".intercalate entries ++ "\n" ++ indent ind ++ "}"
def ppFields (G : List String) (ind : Nat) (outer : List String) (names : List Var) :
    List (String × NTy) → List String
  | [] => []
  | (l, N) :: fs => (indent ind ++ s!"{ppLabel l} : {pp G ind outer names N}") ::
      ppFields G ind outer names fs
def ppFams (G : List String) (ind : Nat) (outer : List String) (names : List Var) :
    List (Family NApp NTy) → List String
  | [] => []
  | ⟨x, c, m, gs, b⟩ :: Fs =>
    let (head, ns) := ppFamHead G names x c m gs
    (indent ind ++ s!"{head} : {pp G ind outer ns b}") :: ppFams G ind outer names Fs
end

end NTy

/-- The normal form of the body of a schema, printed. -/
def Schema.showNormalForm (S : Schema) : String :=
  match S.normalize with
  | some N => NTy.pp S.preds.names 0 [] [] N
  | none => "the body could not be normalized"

end SchemaTypes.Surface
