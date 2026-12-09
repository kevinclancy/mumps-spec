import SchemaTypes.Semantics.Types
import SchemaTypes.Surface.Check

/-!
# Normal forms

The body of a schema has a kind of at most `*`, mentions no free type or index variable, and its
type definitions are not recursive. Evaluating its type variables, applications, abstractions and
type definitions therefore leaves a *first-order* tree, built only from dictionaries, records and
refinements. `NTy` is the type of these trees, so the shape is guaranteed by the type.

## Variables in a normal form

The only index variables left in a normal form are the keys of the enclosing dictionaries (and the
string of a refinement). They are numbered by *level*, from the root: `NAtom.key 0` is the key of
the outermost dictionary on the path, and the string of a refinement at depth `d` (below `d`
dictionaries) is `NAtom.key d`. The declared predicates are the only predicates: every predicate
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

/-- A string in a normal form: the key at a level, or a literal. -/
inductive NAtom where
  | key (ℓ : Nat)
  | lit (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- A declared predicate applied to strings. -/
structure NApp where
  pred : Nat
  args : List NAtom
  deriving DecidableEq, Repr, Inhabited

/-- Normal forms: first-order types. -/
inductive NTy where
  /-- A dictionary. Its key is at the level `d` of the number of dictionaries above it. -/
  | dict (x : String) (c : StrSort) (mode : DictMode) (guards : List NApp) (body : NTy)
      (src : List String)
  | record (fields : List (String × NTy)) (src : List String)
  /-- A refinement. Its string is at the level `d` of the number of dictionaries above it, and it
  satisfies every formula of `φ` (none for `true`). -/
  | refine (x : String) (c : StrSort) (φ : List NApp) (src : List String)
  deriving Repr, Inhabited

/-! ## Semantics -/

/-- The string of an atom, given the keys of the enclosing dictionaries. -/
def NAtom.str (keys : List String) : NAtom → String
  | .key ℓ => keys.getD ℓ ""
  | .lit s => s

/-- `P(a₁, …, aₙ)` holds of the keys. -/
def NApp.Holds (ρ : Interp) (keys : List String) (a : NApp) : Prop :=
  ρ.get a.pred (a.args.map (NAtom.str keys))

/-- `I ∈ ⟦N⟧_{ρ,keys}`: the clauses of `Ty.Mem` for dictionaries, records and refinements. -/
inductive NTy.Mem (ρ : Interp) : List String → NTy → Instance → Prop
  | dict {keys x c m gs b src I} :
      I [] = none →
      (∀ t, (I.sub t).Nonempty → t ≠ "" ∧ c.Admits t ∧ ∀ a ∈ gs, a.Holds ρ (keys ++ [t])) →
      (∀ t, c.Admits t → (∀ a ∈ gs, a.Holds ρ (keys ++ [t])) → m.Covers I t →
        NTy.Mem ρ (keys ++ [t]) b (I.sub t)) →
      NTy.Mem ρ keys (.dict x c m gs b src) I
  | record {keys fs src I} :
      I [] = none →
      (∀ t, (I.sub t).Nonempty → t ∈ fs.map Prod.fst) →
      (∀ f ∈ fs, NTy.Mem ρ keys f.2 (I.sub f.1)) →
      NTy.Mem ρ keys (.record fs src) I
  | refine {keys x c φ src s} :
      c.Admits s → (∀ a ∈ φ, a.Holds ρ (keys ++ [s])) →
      NTy.Mem ρ keys (.refine x c φ src) (Instance.leaf s)

namespace NTy.Mem

variable {ρ : Interp} {keys : List String} {I : Instance}

@[simp] theorem dict_iff {x c m gs b src} :
    NTy.Mem ρ keys (.dict x c m gs b src) I ↔
      I [] = none ∧
      (∀ t, (I.sub t).Nonempty → t ≠ "" ∧ c.Admits t ∧ ∀ a ∈ gs, a.Holds ρ (keys ++ [t])) ∧
      (∀ t, c.Admits t → (∀ a ∈ gs, a.Holds ρ (keys ++ [t])) → m.Covers I t →
        NTy.Mem ρ (keys ++ [t]) b (I.sub t)) := by
  constructor
  · intro h; cases h with | dict h₁ h₂ h₃ => exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩; exact .dict h₁ h₂ h₃

@[simp] theorem record_iff {fs src} :
    NTy.Mem ρ keys (.record fs src) I ↔
      I [] = none ∧ (∀ t, (I.sub t).Nonempty → t ∈ fs.map Prod.fst) ∧
      ∀ f ∈ fs, NTy.Mem ρ keys f.2 (I.sub f.1) := by
  constructor
  · intro h; cases h with | record h₁ h₂ h₃ => exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩; exact .record h₁ h₂ h₃

@[simp] theorem refine_iff {x c φ src} :
    NTy.Mem ρ keys (.refine x c φ src) I ↔
      ∃ s, I = Instance.leaf s ∧ c.Admits s ∧ ∀ a ∈ φ, a.Holds ρ (keys ++ [s]) := by
  constructor
  · intro h; cases h with | refine h₁ h₂ => exact ⟨_, rfl, h₁, h₂⟩
  · rintro ⟨s, rfl, h₁, h₂⟩; exact .refine h₁ h₂

end NTy.Mem

@[simp] theorem NAtom.str_key (keys : List String) (ℓ : Nat) :
    (NAtom.key ℓ).str keys = keys.getD ℓ "" := rfl
@[simp] theorem NAtom.str_lit (keys : List String) (s : String) : (NAtom.lit s).str keys = s := rfl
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

def SVal.Scoped (d : Nat) : SVal → Prop
  | .str (.key ℓ) => ℓ < d
  | _ => True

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

theorem SVal.Scoped.mono {d d' : Nat} (h : d ≤ d') : ∀ {v : SVal}, v.Scoped d → v.Scoped d'
  | .str (.key ℓ), hv => by simp only [SVal.Scoped] at hv ⊢; omega
  | .str (.lit _), _ => trivial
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

theorem SVal.den_append {d : Nat} (hd : keys.length = d) (ext : List String) :
    ∀ {v : SVal}, v.Scoped d → v.den ρ (keys ++ ext) = v.den ρ keys
  | .str (.key ℓ), hv => by
    simp only [SVal.Scoped] at hv
    simp [SVal.den, List.getD_eq_getElem?_getD, List.getElem?_append_left (show ℓ < keys.length by omega)]
  | .str (.lit _), _ => rfl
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

section Resolve

variable {ρ : Interp} {keys : List String}

theorem resolveAtom_val {σ : List SVal} {e : Atom} {v : SVal} (h : resolveAtom σ e = some v) :
    e.val ρ (σ.map (SVal.den ρ keys)) = some (v.den ρ keys) := by
  cases e with
  | var i => simp only [resolveAtom] at h; simp [Atom.val, h]
  | glob j => simp only [resolveAtom, Option.some.injEq] at h; subst h; rfl
  | lit s => simp only [resolveAtom, Option.some.injEq] at h; subst h; rfl

theorem resolveAtom_scoped {d : Nat} {σ : List SVal} (hσ : ∀ v ∈ σ, v.Scoped d) {e : Atom}
    {v : SVal} (h : resolveAtom σ e = some v) : v.Scoped d := by
  cases e with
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

end Resolve

/-! ## Checking arguments -/

/-- The string `a` lies in the sort `c`, if the keys lie in the sorts `ks`. -/
def admitsAt (ks : List StrSort) : NAtom → StrSort → Bool
  | .key ℓ, c => decide (ℓ < ks.length) && StrSort.le (ks.getD ℓ .str) c
  | .lit s, c => StrSort.le (.lit s) c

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
    | .dict x c m gs b, [] =>
      let σ' := .str (.key ks.length) :: σ
      match resolveFormulas σ' gs, nf Δ n (ks ++ [c]) σ' δ src b [] with
      | some gs', some b' => some (.dict x c m gs' b' src)
      | _, _ => none
    | .record fs, [] =>
      (fs.mapM fun f => (nf Δ n ks σ δ src f.2 []).map (f.1, ·)).map (.record · src)
    | .refine x c φ, [] =>
      (resolveFormulas (.str (.key ks.length) :: σ) [φ]).map fun φs => .refine x c φs src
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

theorem forall₂_map_fst {R : (String × α) → (String × β) → Prop}
    (h₁ : ∀ a b, R a b → a.1 = b.1) : ∀ {l : List (String × α)} {l' : List (String × β)},
    Forall₂ R l l' → l.map Prod.fst = l'.map Prod.fst
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by simp [h₁ _ _ h, forall₂_map_fst h₁ hs]

theorem le_admits : ∀ {c d : StrSort} {t : String}, StrSort.le c d = true → c.Admits t → d.Admits t
  | _, .str, _, _, _ => trivial
  | .strPlus, .strPlus, _, _, ht => ht
  | .lit s, .strPlus, t, h, ht => by
    simp only [StrSort.le, bne_iff_ne, ne_eq] at h
    simp only [StrSort.Admits] at ht ⊢
    subst ht; exact h
  | .lit s, .lit s', t, h, ht => by
    simp only [StrSort.le, decide_eq_true_eq] at h
    subst h; exact ht
  | .str, .strPlus, _, h, _ | .str, .lit _, _, h, _ | .strPlus, .lit _, _, h, _ => by
    simp [StrSort.le] at h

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

theorem admitsAt_sound {ks : List StrSort} {keys : List String}
    (hk : Forall₂ (fun s c => StrSort.Admits c s) keys ks) {a : NAtom} {c : StrSort}
    (h : admitsAt ks a c = true) : c.Admits (a.str keys) := by
  cases a with
  | key ℓ =>
    simp only [admitsAt, Bool.and_eq_true, decide_eq_true_eq] at h
    have hl := forall₂_length hk
    exact le_admits h.2 (forall₂_getD hk (by omega))
  | lit s => exact le_admits (t := s) h rfl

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
    | dict x c m gs b =>
      cases args with
      | cons a args => simp [nf] at h
      | nil =>
        simp only [nf] at h
        split at h
        · rename_i gs' b' hgs hb
          simp only [Option.some.injEq] at h; subst h
          have hσ' : ∀ v ∈ (SVal.str (.key ks.length) :: σ), v.Scoped (ks ++ [c]).length := by
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · simp [SVal.Scoped]
            · exact (hσ v hv).mono (by simp)
          have henv : ∀ t, (SVal.str (.key ks.length) :: σ).map (SVal.den ρ (keys ++ [t])) =
              .str t :: σ.map (SVal.den ρ keys) := by
            intro t
            simp [SVal.den, SVal.map_den_append hl [t] hσ, ← hl]
          have hguards : ∀ t, (∀ φ ∈ gs, φ.Holds ρ (.str t :: σ.map (SVal.den ρ keys))) ↔
              ∀ a ∈ gs', a.Holds ρ (keys ++ [t]) := by
            intro t
            rw [← henv t]
            exact resolveFormulas_holds hgs
          simp only [List.map_nil, Ty.Mem.dict_nil, NTy.Mem.dict_iff, hguards]
          refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => ?_))
          refine imp_congr_right fun hct => imp_congr_right fun _ => imp_congr_right fun _ => ?_
          have := nf_iff hρ n _ _ _ _ _ _ _ hb (keys ++ [t]) (forall₂_append_single hk hct) hσ'
            (hδ.mono (by simp)) (by simp) (I.sub t)
          rw [← this, henv t, NClosure.denList_append hl [t] hδ]
          simp
        · simp at h
    | record fs =>
      cases args with
      | cons a args => simp [nf] at h
      | nil =>
        simp only [nf, Option.map_eq_some_iff] at h
        obtain ⟨fs', hfs, rfl⟩ := h
        have h₂ := mapM_some hfs
        have hlab : fs.map Prod.fst = fs'.map Prod.fst := by
          refine forall₂_map_fst (fun f f' hf => ?_) h₂
          simp only [Option.map_eq_some_iff] at hf
          obtain ⟨_, _, rfl⟩ := hf; rfl
        simp only [List.map_nil, Ty.Mem.record_nil, NTy.Mem.record_iff, hlab]
        refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
        refine forall₂_forall_iff (fun f f' hf => ?_) h₂
        simp only [Option.map_eq_some_iff] at hf
        obtain ⟨N', hN', rfl⟩ := hf
        exact nf_iff hρ n _ _ _ _ _ _ _ hN' keys hk hσ hδ (by simp) _
    | refine x c φ =>
      cases args with
      | cons a args => simp [nf] at h
      | nil =>
        simp only [nf, Option.map_eq_some_iff] at h
        obtain ⟨φs, hφs, rfl⟩ := h
        have henv : ∀ s, (SVal.str (.key ks.length) :: σ).map (SVal.den ρ (keys ++ [s])) =
            .str s :: σ.map (SVal.den ρ keys) := by
          intro s
          simp [SVal.den, SVal.map_den_append hl [s] hσ, ← hl]
        have hφ : ∀ s, φ.Holds ρ (.str s :: σ.map (SVal.den ρ keys)) ↔
            ∀ a ∈ φs, a.Holds ρ (keys ++ [s]) := by
          intro s
          rw [← henv s, ← resolveFormulas_holds hφs]
          simp
        simp [hφ]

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

def ppAtom (names : List String) : NAtom → String
  | .key ℓ => names.getD ℓ s!"#{ℓ}"
  | .lit s => s.quote

def ppApp (G names : List String) (a : NApp) : String :=
  s!"{G.getD a.pred s!"#g{a.pred}"}({", ".intercalate (a.args.map (ppAtom names))})"

/-- The comment naming the provenance of a node, if it differs from its parent's. -/
def ppSrc (outer src : List String) : String :=
  if src == outer then ""
  else if src.isEmpty then "/- in body -/ "
  else s!"/- in {".".intercalate src} -/ "

def indent (n : Nat) : String := "".pushn ' ' n

mutual
/-- Print a normal form. `G` are the names of the declared predicates, `ind` the indentation,
`outer` the provenance of the parent, and `names` the names of the keys, by level. -/
def pp (G : List String) (ind : Nat) (outer names : List String) : NTy → String
  | .refine x c φ src =>
    ppSrc outer src ++
      if φ.isEmpty then ppStrSort c
      else
        let x' := freshName (names ++ G) x
        s!"\{ {x'} : {ppStrSort c} | {", ".intercalate (φ.map (ppApp G (names ++ [x'])))} }"
  | .dict x c m gs b src =>
    let x' := freshName (names ++ G) x
    let ns := names ++ [x']
    let guards := ", ".intercalate (gs.map (ppApp G ns))
    -- as in `Pretty.ppTy`: a total dictionary without guards has the guard `true`
    let head := match m, gs with
      | .subset, [] => ""
      | .subset, _ => " in " ++ guards
      | .total, [] => " true"
      | .total, _ => " " ++ guards
    ppSrc outer src ++ s!"\{ [{x'} : {ppStrSort c}]{head} : {pp G ind src ns b} }"
  | .record fs src =>
    ppSrc outer src ++ "{\n" ++ ppFields G (ind + 2) src names fs ++ "\n" ++ indent ind ++ "}"
def ppFields (G : List String) (ind : Nat) (outer names : List String) :
    List (String × NTy) → String
  | [] => ""
  | [(l, N)] => indent ind ++ s!"{l} : {pp G ind outer names N}"
  | (l, N) :: fs => indent ind ++ s!"{l} : {pp G ind outer names N},\n" ++
      ppFields G ind outer names fs
end

end NTy

/-- The normal form of the body of a schema, printed. -/
def Schema.showNormalForm (S : Schema) : String :=
  match S.normalize with
  | some N => NTy.pp S.preds.names 0 [] [] N
  | none => "the body could not be normalized"

end SchemaTypes.Surface
