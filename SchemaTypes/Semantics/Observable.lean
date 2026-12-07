import SchemaTypes.Semantics.Types
import SchemaTypes.Surface.Check

/-!
# Observable predicates

A predicate `P` of a schema is *observable* when the database determines it: there is a location
`^g(…)`, computed from the arguments of `P`, such that in every conforming database `P(t₁, …, tₙ)`
holds exactly when `$DATA` is true at that location. The typical location is the entry of a total
dictionary guarded by `P`, whose value type is populated.

## The check

A *path template* (`List Seg`) describes the location: a record label, or a component `tₘ` of the
tuple, at each step. `locCheck S i π` walks the body of `S` along `π`, evaluating type variables,
applications and type definitions on the way, with a *symbolic* environment: an index variable
denotes a declared predicate, a component of the tuple, or a literal. It checks that

* every dictionary on the path is total, and its key sort admits the component used as its key;
* every guard on the path follows from `P(t₁, …, tₙ)`: it is `P(t₁, …, tₙ)` itself, a requirement
  of `P`'s signature, or `true`;
* the last dictionary is guarded by `P(t₁, …, tₙ)`; and
* the value type of the last dictionary is populated: it is a refinement, or a record with a
  populated field, after evaluation.

`locCheck_sound` states that the check is sound. The symbolic walk mirrors the semantics
(`Ty.Mem`), so the proof follows the walk step by step.

`findLoc` searches for a path template, and `observableCheck` checks every predicate of a schema
with the template the search finds. Only `locCheck` is trusted: the search just proposes templates.
-/

namespace SchemaTypes.Surface.Obs

/-! ## Symbolic values -/

/-- A symbolic index value. -/
inductive SVal where
  /-- The declared predicate that is variable `i` of the schema's context. -/
  | decl (i : Nat)
  /-- The component `m` of the tuple. -/
  | comp (m : Nat)
  /-- A literal. -/
  | lit (s : String)
  deriving DecidableEq, Repr

/-- A symbolic closure: the definition of a type variable, with symbolic environments. -/
inductive SClosure where
  | mk (ty : Ty) (env : List SVal) (tenv : List SClosure)

/-- A symbolic argument. -/
inductive SArg where
  | idx (v : SVal)
  | ty (c : SClosure)

section Den

variable (η : Env) (ts : List String)

/-- The value of a symbolic value, for the interpretation `η` of the declared predicates and the
tuple `ts`. -/
def SVal.den : SVal → Val
  | .decl i => η.getD i (.str "")
  | .comp m => .str (ts.getD m "")
  | .lit s => .str s

mutual
def SClosure.den : SClosure → Closure
  | .mk τ σ δ => .mk τ (σ.map (SVal.den η ts)) (SClosure.denList δ)
def SClosure.denList : List SClosure → List Closure
  | [] => []
  | c :: cs => SClosure.den c :: SClosure.denList cs
end

def SArg.den : SArg → Arg
  | .idx v => .idx (v.den η ts)
  | .ty c => .ty (c.den η ts)

theorem SClosure.denList_getElem? : ∀ (δ : List SClosure) (X : Nat),
    (SClosure.denList η ts δ)[X]? = (δ[X]?).map (SClosure.den η ts)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: δ, X + 1 => by simp [SClosure.denList, SClosure.denList_getElem? δ X]

end Den

/-! ## Evaluating the head of a type -/

/-- Evaluate type variables, applications, type definitions and abstractions at the head of a type,
until a dictionary, record or refinement with no pending arguments. -/
def unfold : Nat → List SVal → List SClosure → Ty → List SArg →
    Option (List SVal × List SClosure × Ty)
  | 0, _, _, _, _ => none
  | n + 1, σ, δ, τ, args =>
    match τ, args with
    | .var X, args =>
      match δ[X]? with
      | some (.mk τ' σ' δ') => unfold n σ' δ' τ' args
      | none => none
    | .tapp τ' s, args => unfold n σ δ τ' (.ty (.mk s σ δ) :: args)
    | .iapp τ' (.var i), args =>
      match σ[i]? with
      | some v => unfold n σ δ τ' (.idx v :: args)
      | none => none
    | .iapp τ' (.lit s), args => unfold n σ δ τ' (.idx (.lit s) :: args)
    | .tlet _ τ' s, args => unfold n σ (.mk τ' σ δ :: δ) s args
    | .plam _ τ', args => unfold n σ δ τ' args
    | .ilam _ _ τ', .idx v :: args => unfold n (v :: σ) δ τ' args
    | .tlam _ _ τ', .ty c :: args => unfold n σ (c :: δ) τ' args
    | .dict x c m gs b, [] => some (σ, δ, .dict x c m gs b)
    | .record fs, [] => some (σ, δ, .record fs)
    | .refine x c φ, [] => some (σ, δ, .refine x c φ)
    | _, _ => none

section Sound

variable {η : Env} {ts : List String}

theorem unfold_sound : ∀ (n : Nat) (σ : List SVal) (δ : List SClosure) (τ : Ty) (args : List SArg)
    (σ' : List SVal) (δ' : List SClosure) (τ' : Ty) (I : Instance),
    unfold n σ δ τ args = some (σ', δ', τ') →
    Ty.Mem (σ.map (SVal.den η ts)) (SClosure.denList η ts δ) τ (args.map (SArg.den η ts)) I →
    Ty.Mem (σ'.map (SVal.den η ts)) (SClosure.denList η ts δ') τ' [] I
  | 0, _, _, _, _, _, _, _, _, h, _ => by simp [unfold] at h
  | n + 1, σ, δ, τ, args, σ', δ', τ', I, h, hm => by
    cases τ with
    | var X =>
      simp only [unfold] at h
      cases hX : δ[X]? with
      | none => simp [hX] at h
      | some c =>
        obtain ⟨τ₁, σ₁, δ₁⟩ := c
        simp only [hX] at h
        refine unfold_sound n _ _ _ _ _ _ _ _ h ?_
        simp only [Ty.Mem.var_iff, SClosure.denList_getElem?, hX, Option.map_some,
          Option.some.injEq, exists_eq_left'] at hm
        simpa [SClosure.den] using hm
    | tapp τ₁ s =>
      simp only [unfold] at h
      refine unfold_sound n _ _ _ _ _ _ _ _ h ?_
      simpa [SArg.den, SClosure.den] using hm
    | iapp τ₁ e =>
      cases e with
      | var i =>
        simp only [unfold] at h
        cases hi : σ[i]? with
        | none => simp [hi] at h
        | some v =>
          simp only [hi] at h
          refine unfold_sound n _ _ _ _ _ _ _ _ h ?_
          simp only [Ty.Mem.iapp_iff, Atom.val_var, List.getElem?_map, hi, Option.map_some,
            Option.some.injEq, exists_eq_left'] at hm
          simpa [SArg.den] using hm
      | lit s =>
        simp only [unfold] at h
        refine unfold_sound n _ _ _ _ _ _ _ _ h ?_
        simp only [Ty.Mem.iapp_iff, Atom.val_lit, Option.some.injEq, exists_eq_left'] at hm
        simpa [SArg.den, SVal.den] using hm
    | tlet X τ₁ s =>
      simp only [unfold] at h
      refine unfold_sound n _ _ _ _ _ _ _ _ h ?_
      simpa [SClosure.denList, SClosure.den] using hm
    | plam φ τ₁ =>
      simp only [unfold] at h
      exact unfold_sound n _ _ _ _ _ _ _ _ h (by simpa using hm)
    | ilam x q τ₁ =>
      cases args with
      | nil => simp [unfold] at h
      | cons a args =>
        cases a with
        | idx v =>
          simp only [unfold] at h
          refine unfold_sound n _ _ _ _ _ _ _ _ h ?_
          simp only [List.map_cons, SArg.den, Ty.Mem.ilam_idx] at hm
          simpa using hm.2
        | ty c => simp [unfold] at h
    | tlam X κ τ₁ =>
      cases args with
      | nil => simp [unfold] at h
      | cons a args =>
        cases a with
        | ty c =>
          simp only [unfold] at h
          refine unfold_sound n _ _ _ _ _ _ _ _ h ?_
          simp only [List.map_cons, SArg.den, Ty.Mem.tlam_ty] at hm
          simpa [SClosure.denList] using hm
        | idx v => simp [unfold] at h
    | dict x c m gs b =>
      cases args with
      | nil =>
        simp only [unfold, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simpa using hm
      | cons a args => simp [unfold] at h
    | record fs =>
      cases args with
      | nil =>
        simp only [unfold, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simpa using hm
      | cons a args => simp [unfold] at h
    | refine x c φ =>
      cases args with
      | nil =>
        simp only [unfold, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simpa using hm
      | cons a args => simp [unfold] at h

end Sound

/-! ## Populated types -/

/-- The type is populated: after evaluation, a refinement, or a record with a populated field. -/
def pop : Nat → List SVal → List SClosure → Ty → Bool
  | 0, _, _, _ => false
  | n + 1, σ, δ, τ =>
    match unfold n σ δ τ [] with
    | some (_, _, .refine _ _ _) => true
    | some (σ', δ', .record fs) => fs.any fun f => pop n σ' δ' f.2
    | _ => false

theorem pop_sound {η : Env} {ts : List String} : ∀ (n : Nat) (σ : List SVal) (δ : List SClosure)
    (τ : Ty) (I : Instance), pop n σ δ τ = true →
    Ty.Mem (σ.map (SVal.den η ts)) (SClosure.denList η ts δ) τ [] I → I.Nonempty
  | 0, _, _, _, _, h, _ => by simp [pop] at h
  | n + 1, σ, δ, τ, I, h, hm => by
    simp only [pop] at h
    split at h
    · rename_i σ' δ' x c φ hu
      have := unfold_sound n σ δ τ [] _ _ _ I hu (by simpa using hm)
      simp only [Ty.Mem.refine_nil] at this
      obtain ⟨s, rfl, -⟩ := this
      exact Instance.leaf_nonempty s
    · rename_i σ' δ' fs hu
      have := unfold_sound n σ δ τ [] _ _ _ I hu (by simpa using hm)
      simp only [Ty.Mem.record_nil] at this
      obtain ⟨f, hf, hp⟩ := List.any_eq_true.mp h
      exact Instance.Nonempty.of_sub (pop_sound n σ' δ' f.2 _ hp (this.2.2 f hf))
    · simp at h

/-! ## Guards -/

/-- A predicate application with symbolic head and arguments. -/
structure SApp where
  head : SVal
  args : List SVal
  deriving DecidableEq, Repr

def resolveAtom (σ : List SVal) : Atom → Option SVal
  | .var i => σ[i]?
  | .lit s => some (.lit s)

def resolveAtoms (σ : List SVal) : List Atom → Option (List SVal)
  | [] => some []
  | e :: es =>
    match resolveAtom σ e, resolveAtoms σ es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- The symbolic form of a predicate application in the symbolic environment `σ`. -/
def resolve (σ : List SVal) (α : PredApp) : Option SApp :=
  match resolveAtom σ α.head, resolveAtoms σ α.args with
  | some h, some as => some ⟨h, as⟩
  | _, _ => none

/-- The strings of a list of values, if they are all strings. -/
def strsOf : List Val → Option (List String)
  | [] => some []
  | .str s :: vs => (strsOf vs).map (s :: ·)
  | .rel _ :: _ => none

/-- The truth of a symbolic application. -/
def SApp.Holds (η : Env) (ts : List String) (a : SApp) : Prop :=
  match a.head.den η ts, strsOf (a.args.map (SVal.den η ts)) with
  | .rel R, some us => R us
  | _, _ => False

section Sound

variable {η : Env} {ts : List String}

theorem resolveAtom_val {σ : List SVal} {e : Atom} {v : SVal} (h : resolveAtom σ e = some v) :
    e.val (σ.map (SVal.den η ts)) = some (v.den η ts) := by
  cases e with
  | var i => simp only [resolveAtom] at h; simp [Atom.val, h]
  | lit s => simp only [resolveAtom, Option.some.injEq] at h; subst h; rfl

theorem resolveAtoms_strs {σ : List SVal} : ∀ {es : List Atom} {vs : List SVal},
    resolveAtoms σ es = some vs →
    Atom.strs (σ.map (SVal.den η ts)) es = strsOf (vs.map (SVal.den η ts))
  | [], vs, h => by simp only [resolveAtoms, Option.some.injEq] at h; subst h; rfl
  | e :: es, vs, h => by
    simp only [resolveAtoms] at h
    split at h
    · rename_i v vs' he hes
      simp only [Option.some.injEq] at h; subst h
      simp only [Atom.strs_cons, resolveAtom_val he, resolveAtoms_strs hes, List.map_cons]
      cases v.den η ts with
      | str s =>
        simp only [strsOf]
        cases strsOf (vs'.map (SVal.den η ts)) <;> rfl
      | rel R => rfl
    · simp at h

theorem resolve_holds {σ : List SVal} {α : PredApp} {a : SApp} (h : resolve σ α = some a) :
    α.Holds (σ.map (SVal.den η ts)) ↔ a.Holds η ts := by
  obtain ⟨hd, args⟩ := α
  simp only [resolve] at h
  split at h
  · rename_i v vs hv hvs
    simp only [Option.some.injEq] at h; subst h
    simp only [PredApp.Holds, SApp.Holds, resolveAtom_val hv, resolveAtoms_strs hvs]
    cases SVal.den η ts v <;> cases strsOf (List.map (SVal.den η ts) vs) <;> rfl
  · simp at h

end Sound

/-! ## Walking along a path -/

/-- A step of a path template: a record label, or a dictionary key that is component `m` of the
tuple. -/
inductive Seg where
  | field (l : String)
  | comp (m : Nat)
  deriving DecidableEq, Repr

/-- The location that a path template denotes for the tuple `ts`. -/
def Seg.inst (ts : List String) : List Seg → List String
  | [] => []
  | .field l :: π => l :: Seg.inst ts π
  | .comp m :: π => ts.getD m "" :: Seg.inst ts π

/-- A dictionary on a path: its key sort, mode, key component, guards, and the symbolic
environment of the guards (with the key first). -/
structure Level where
  sort : StrSort
  mode : DictMode
  comp : Nat
  guards : List Formula
  env : List SVal

def findField (l : String) : List (String × Ty) → Option Ty
  | [] => none
  | (l', τ) :: fs => if l' = l then some τ else findField l fs

theorem findField_mem {l : String} : ∀ {fs : List (String × Ty)} {τ : Ty},
    findField l fs = some τ → (l, τ) ∈ fs
  | [], _, h => by simp [findField] at h
  | (l', τ') :: fs, τ, h => by
    simp only [findField] at h
    split at h
    · rename_i hl; simp only [Option.some.injEq] at h; subst hl; subst h; exact .head _
    · exact .tail _ (findField_mem h)

/-- Walk along a path template. Returns the dictionaries on the path, and the value type of the
last one with its environments. -/
def walk : Nat → List SVal → List SClosure → Ty → List Seg →
    Option (List Level × List SVal × List SClosure × Ty)
  | 0, _, _, _, _ => none
  | n + 1, σ, δ, τ, π =>
    match unfold n σ δ τ [], π with
    | some (σ', δ', .record fs), .field l :: π' =>
      match findField l fs with
      | some τ' => walk n σ' δ' τ' π'
      | none => none
    | some (σ', δ', .dict _ c m gs b), .comp k :: π' =>
      match π' with
      | [] => some ([⟨c, m, k, gs, .comp k :: σ'⟩], .comp k :: σ', δ', b)
      | _ :: _ => (walk n (.comp k :: σ') δ' b π').map fun (lvs, fin) =>
          (⟨c, m, k, gs, .comp k :: σ'⟩ :: lvs, fin)
    | _, _ => none

/-- A dictionary on the path is *open* for the tuple: it is total, its key sort admits the key, and
its guards hold. -/
def Level.Open (η : Env) (ts : List String) (lv : Level) : Prop :=
  lv.mode = .total ∧ lv.sort.Admits (ts.getD lv.comp "") ∧
    ∀ φ ∈ lv.guards, φ.Holds (lv.env.map (SVal.den η ts))

section Sound

variable {η : Env} {ts : List String}

theorem nonempty_of_subPath {I : Instance} : ∀ {p : List String},
    (I.subPath p).Nonempty → I.Nonempty
  | [], h => h
  | t :: _, h => Instance.Nonempty.of_sub (nonempty_of_subPath (I := I.sub t) h)

/-- If every dictionary on the path is open, the value of the last one at the location is a member
of its value type. -/
theorem walk_forward : ∀ (n : Nat) (σ : List SVal) (δ : List SClosure) (τ : Ty) (π : List Seg)
    (lvs : List Level) (σf : List SVal) (δf : List SClosure) (τf : Ty) (I : Instance),
    walk n σ δ τ π = some (lvs, σf, δf, τf) →
    Ty.Mem (σ.map (SVal.den η ts)) (SClosure.denList η ts δ) τ [] I →
    (∀ lv ∈ lvs, lv.Open η ts) →
    Ty.Mem (σf.map (SVal.den η ts)) (SClosure.denList η ts δf) τf [] (I.subPath (Seg.inst ts π))
  | 0, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [walk] at h
  | n + 1, σ, δ, τ, π, lvs, σf, δf, τf, I, h, hm, hopen => by
    simp only [walk] at h
    split at h
    · rename_i σ' δ' fs l π' hu
      split at h
      · rename_i τ' hf
        have hr := unfold_sound n σ δ τ [] _ _ _ I hu (by simpa using hm)
        simp only [Ty.Mem.record_nil] at hr
        have := walk_forward n _ _ _ _ _ _ _ _ _ h (hr.2.2 _ (findField_mem hf)) hopen
        simpa [Seg.inst, Instance.subPath_cons] using this
      · simp at h
    · rename_i σ' δ' x c m gs b k π' hu
      have hd := unfold_sound n σ δ τ [] _ _ _ I hu (by simpa using hm)
      simp only [Ty.Mem.dict_nil] at hd
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨hmode, hadm, hg⟩ := hopen _ (List.mem_singleton_self _)
        subst hmode
        have := hd.2.2 _ hadm (by simpa [SVal.den] using hg) trivial
        simpa [Seg.inst, Instance.subPath_cons, SVal.den] using this
      · rename_i s π''
        cases hw : walk n (.comp k :: σ') δ' b (s :: π'') with
        | none => simp [hw] at h
        | some r =>
          obtain ⟨lvs', fin⟩ := r
          simp only [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hmode, hadm, hg⟩ := hopen _ (List.mem_cons_self ..)
          subst hmode
          have hb := hd.2.2 _ hadm (by simpa [SVal.den] using hg) trivial
          have := walk_forward n _ _ _ _ _ _ _ _ _ hw (by simpa [SVal.den] using hb)
            (fun lv hlv => hopen lv (List.mem_cons_of_mem _ hlv))
          simpa [Seg.inst, Instance.subPath_cons] using this
    · simp at h

/-- If a value is stored at or below the location, every guard on the path holds. -/
theorem walk_backward : ∀ (n : Nat) (σ : List SVal) (δ : List SClosure) (τ : Ty) (π : List Seg)
    (lvs : List Level) (σf : List SVal) (δf : List SClosure) (τf : Ty) (I : Instance),
    walk n σ δ τ π = some (lvs, σf, δf, τf) →
    Ty.Mem (σ.map (SVal.den η ts)) (SClosure.denList η ts δ) τ [] I →
    (I.subPath (Seg.inst ts π)).Nonempty →
    ∀ lv ∈ lvs, ∀ φ ∈ lv.guards, φ.Holds (lv.env.map (SVal.den η ts))
  | 0, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [walk] at h
  | n + 1, σ, δ, τ, π, lvs, σf, δf, τf, I, h, hm, hne => by
    simp only [walk] at h
    split at h
    · rename_i σ' δ' fs l π' hu
      split at h
      · rename_i τ' hf
        have hr := unfold_sound n σ δ τ [] _ _ _ I hu (by simpa using hm)
        simp only [Ty.Mem.record_nil] at hr
        exact walk_backward n _ _ _ _ _ _ _ _ _ h (hr.2.2 _ (findField_mem hf))
          (by simpa [Seg.inst, Instance.subPath_cons] using hne)
      · simp at h
    · rename_i σ' δ' x c m gs b k π' hu
      have hd := unfold_sound n σ δ τ [] _ _ _ I hu (by simpa using hm)
      simp only [Ty.Mem.dict_nil] at hd
      simp only [Seg.inst, Instance.subPath_cons] at hne
      have hkey := hd.2.1 _ (nonempty_of_subPath hne)
      have hg : ∀ φ ∈ gs, φ.Holds ((SVal.comp k :: σ').map (SVal.den η ts)) := by
        simpa [SVal.den] using hkey.2.2
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        intro lv hlv
        simp only [List.mem_singleton] at hlv
        subst hlv
        exact hg
      · rename_i s π''
        cases hw : walk n (.comp k :: σ') δ' b (s :: π'') with
        | none => simp [hw] at h
        | some r =>
          obtain ⟨lvs', fin⟩ := r
          simp only [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have hcov : m.Covers I (ts.getD k "") := by
            cases m
            · trivial
            · exact nonempty_of_subPath hne
          have hb := hd.2.2 _ hkey.2.1 hkey.2.2 hcov
          intro lv hlv
          rcases List.mem_cons.mp hlv with rfl | hlv
          · exact hg
          · exact walk_backward n _ _ _ _ _ _ _ _ _ hw (by simpa [SVal.den] using hb) hne lv hlv
    · simp at h

/-- If a value is stored at or below the location, every key on the path is nonempty. -/
theorem walk_keys : ∀ (n : Nat) (σ : List SVal) (δ : List SClosure) (τ : Ty) (π : List Seg)
    (lvs : List Level) (σf : List SVal) (δf : List SClosure) (τf : Ty) (I : Instance),
    walk n σ δ τ π = some (lvs, σf, δf, τf) →
    Ty.Mem (σ.map (SVal.den η ts)) (SClosure.denList η ts δ) τ [] I →
    (I.subPath (Seg.inst ts π)).Nonempty →
    ∀ lv ∈ lvs, ts.getD lv.comp "" ≠ ""
  | 0, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [walk] at h
  | n + 1, σ, δ, τ, π, lvs, σf, δf, τf, I, h, hm, hne => by
    simp only [walk] at h
    split at h
    · rename_i σ' δ' fs l π' hu
      split at h
      · rename_i τ' hf
        have hr := unfold_sound n σ δ τ [] _ _ _ I hu (by simpa using hm)
        simp only [Ty.Mem.record_nil] at hr
        exact walk_keys n _ _ _ _ _ _ _ _ _ h (hr.2.2 _ (findField_mem hf))
          (by simpa [Seg.inst, Instance.subPath_cons] using hne)
      · simp at h
    · rename_i σ' δ' x c m gs b k π' hu
      have hd := unfold_sound n σ δ τ [] _ _ _ I hu (by simpa using hm)
      simp only [Ty.Mem.dict_nil] at hd
      simp only [Seg.inst, Instance.subPath_cons] at hne
      have hkey := hd.2.1 _ (nonempty_of_subPath hne)
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        intro lv hlv
        simp only [List.mem_singleton] at hlv
        subst hlv
        exact hkey.1
      · rename_i s π''
        cases hw : walk n (.comp k :: σ') δ' b (s :: π'') with
        | none => simp [hw] at h
        | some r =>
          obtain ⟨lvs', fin⟩ := r
          simp only [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have hcov : m.Covers I (ts.getD k "") := by
            cases m
            · trivial
            · exact nonempty_of_subPath hne
          have hb := hd.2.2 _ hkey.2.1 hkey.2.2 hcov
          intro lv hlv
          rcases List.mem_cons.mp hlv with rfl | hlv
          · exact hkey.1
          · exact walk_keys n _ _ _ _ _ _ _ _ _ hw (by simpa [SVal.den] using hb) hne lv hlv
    · simp at h

end Sound

/-! ## The check -/

/-- The symbolic environment of the requirements of the predicate `i` of arity `n`, in a context of
`k` predicates: the formals, then the predicates declared before it. -/
def reqEnv (k i n : Nat) : List SVal :=
  (List.range n).map .comp ++ (List.range (k - (i + 1))).map fun j => .decl (i + 1 + j)

/-- `P(t₁, …, tₙ)` for the predicate `i` of arity `n`. -/
def predApp (i n : Nat) : SApp := ⟨.decl i, (List.range n).map .comp⟩

/-- A guard follows from the facts `E`. -/
def guardOk (E : List SApp) (env : List SVal) : Formula → Bool
  | .true => true
  | .app α =>
    match resolve env α with
    | some a => E.contains a
    | none => false

/-- The guard is `P(t₁, …, tₙ)`. -/
def isPredGuard (i n : Nat) (env : List SVal) : Formula → Bool
  | .app α => resolve env α == some (predApp i n)
  | .true => false

/-- The default number of evaluation steps. -/
def defaultFuel : Nat := 10000

/-- Check that the path template `π` locates the predicate `i` of `S`. -/
def locCheck (S : Schema) (i : Nat) (π : List Seg) (fuel : Nat := defaultFuel) : Bool :=
  match S.ctx[i]? with
  | some (.var _ (.pred sig)) =>
    let k := S.ctx.length
    let n := sig.arity
    let E := predApp i n :: sig.reqs.filterMap (resolve (reqEnv k i n))
    match walk fuel ((List.range k).map .decl) [] S.body π with
    | some (lvs, σf, δf, τf) =>
      lvs.any (fun lv => lv.guards.any (isPredGuard i n lv.env)) &&
      (List.range n).all (fun m => lvs.any (·.comp == m)) &&
      lvs.all (fun lv => lv.mode == .total && decide (lv.comp < n) &&
        StrSort.le (sig.sorts.getD lv.comp .str) lv.sort && lv.guards.all (guardOk E lv.env)) &&
      pop fuel σf δf τf
    | none => false
  | _ => false

/-! ## Soundness -/

theorem sat_get : ∀ (Ω : Ctx) (η : Env), (∀ e ∈ Ω, ∃ x q, e = Entry.var x q) → Env.Sat η Ω →
    η.length = Ω.length ∧ ∀ (i : Nat) (x : String) (q : IdxSort), Ω[i]? = some (Entry.var x q) →
      ∃ v, η[i]? = some v ∧ q.Sem (η.drop (i + 1)) v
  | [], η, _, h => by simp at h; subst h; simp
  | e :: Ω, η, hv, h => by
    obtain ⟨x, q, rfl⟩ := hv e (List.mem_cons_self ..)
    simp only [Env.sat_var] at h
    obtain ⟨v, η', rfl, hs, hq⟩ := h
    obtain ⟨hlen, hget⟩ := sat_get Ω η' (fun e he => hv e (List.mem_cons_of_mem _ he)) hs
    refine ⟨by simp [hlen], ?_⟩
    intro i y r hi
    cases i with
    | zero => simp at hi; obtain ⟨rfl, rfl⟩ := hi; exact ⟨v, rfl, by simpa using hq⟩
    | succ i => simpa using hget i y r (by simpa using hi)

theorem schema_ctx_vars (S : Schema) : ∀ e ∈ S.ctx, ∃ x q, e = Entry.var x q := by
  intro e he
  simp only [Schema.ctx, List.mem_reverse, List.mem_map] at he
  obtain ⟨⟨P, Sg⟩, -, rfl⟩ := he
  exact ⟨P, _, rfl⟩

section Sound

variable {η : Env} {ts : List String}

theorem decls_den {k : Nat} (hk : k = η.length) :
    ((List.range k).map SVal.decl).map (SVal.den η ts) = η := by
  subst hk
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp [SVal.den, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

theorem strsOf_map_str : ∀ (l : List String), strsOf (l.map Val.str) = some l
  | [] => rfl
  | s :: l => by simp [strsOf, strsOf_map_str l]

theorem comps_den {n : Nat} (hn : ts.length = n) :
    ((List.range n).map SVal.comp).map (SVal.den η ts) = ts.map Val.str := by
  subst hn
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp [SVal.den, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h₂)]

theorem reqEnv_den {k i n : Nat} (hk : η.length = k) (hn : ts.length = n) :
    (reqEnv k i n).map (SVal.den η ts) = ts.map Val.str ++ η.drop (i + 1) := by
  simp only [reqEnv, List.map_append, List.map_map]
  rw [show ((List.range n).map (SVal.den η ts ∘ SVal.comp)) =
      ((List.range n).map SVal.comp).map (SVal.den η ts) by simp, comps_den hn]
  congr 1
  apply List.ext_getElem (by simp [hk])
  intro j h₁ h₂
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, SVal.den,
    List.getElem_drop]
  simp [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp at h₂; omega)]
  simp [Nat.add_assoc]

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

/-- **Soundness of the check.** If `π` locates the predicate `i`, then in every database that
conforms to `S`, a tuple of the right length is in the predicate exactly when a value is stored at
or below its location. -/
theorem locCheck_sound {S : Schema} {i : Nat} {π : List Seg} {fuel : Nat}
    (h : locCheck S i π fuel = true) {η : Env} {I : Instance} (hη : η.Sat S.ctx)
    (hI : S.Conforms η I) {x : String} {sig : PredSig}
    (hi : S.ctx[i]? = some (.var x (.pred sig))) {R : List String → Prop}
    (hR : η[i]? = some (.rel R)) {ts : List String} (hts : ts.length = sig.arity) :
    R ts ↔ I.Active (Seg.inst ts π) := by
  obtain ⟨hlen, hget⟩ := sat_get S.ctx η (schema_ctx_vars S) hη
  obtain ⟨v, hv, hsem⟩ := hget i x _ hi
  rw [hR] at hv; cases hv
  simp only [IdxSort.sem_pred_rel] at hsem
  have hI' : Ty.Mem (((List.range S.ctx.length).map SVal.decl).map (SVal.den η ts))
      (SClosure.denList η ts []) S.body (([] : List SArg).map (SArg.den η ts)) I := by
    rw [decls_den hlen.symm]; exact hI
  have hdecl : SVal.den η ts (.decl i) = .rel R := by
    simp [SVal.den, List.getD_eq_getElem?_getD, hR]
  have hpred : (predApp i sig.arity).Holds η ts ↔ R ts := by
    simp only [SApp.Holds, predApp, hdecl, comps_den hts, strsOf_map_str]
  simp only [locCheck, hi] at h
  split at h
  · rename_i lvs σf δf τf hw
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨lvP, hlvP, φP, hφP, hisP⟩, -⟩, hall⟩, hpop⟩ := h
    constructor
    · intro hRts
      obtain ⟨hadm, hreqs⟩ := hsem ts hRts
      have hopen : ∀ lv ∈ lvs, lv.Open η ts := by
        intro lv hlv
        obtain ⟨⟨⟨hmode, hcomp⟩, hle⟩, hguards⟩ := hall lv hlv
        refine ⟨hmode, le_admits hle (forall₂_getD hadm (by omega)), ?_⟩
        intro φ hφ
        have hok := hguards φ hφ
        cases φ with
        | true => trivial
        | app α =>
          simp only [guardOk] at hok
          split at hok
          · rename_i a ha
            rw [Formula.holds_app, resolve_holds ha]
            simp only [List.contains_iff_mem, List.mem_cons, List.mem_filterMap] at hok
            rcases hok with rfl | ⟨r, hr, hra⟩
            · exact hpred.mpr hRts
            · have := (resolve_holds (η := η) (ts := ts) hra).mp
              rw [reqEnv_den (by simp [hlen]) hts] at this
              exact this (hreqs r hr)
          · simp at hok
      have hm := walk_forward _ _ _ _ _ _ _ _ _ _ hw hI' hopen
      exact pop_sound _ _ _ _ _ hpop hm
    · intro hact
      have hg := walk_backward _ _ _ _ _ _ _ _ _ _ hw hI' hact lvP hlvP φP hφP
      cases φP with
      | true => simp [isPredGuard] at hisP
      | app α =>
        simp only [isPredGuard, beq_iff_eq] at hisP
        rw [Formula.holds_app, resolve_holds hisP] at hg
        exact hpred.mp hg
  · simp at h

/-- The components of a tuple in an observable predicate are nonempty strings, since they are the
keys of its location. -/
theorem locCheck_nonempty {S : Schema} {i : Nat} {π : List Seg} {fuel : Nat}
    (h : locCheck S i π fuel = true) {η : Env} {I : Instance} (hη : η.Sat S.ctx)
    (hI : S.Conforms η I) {x : String} {sig : PredSig}
    (hi : S.ctx[i]? = some (.var x (.pred sig))) {R : List String → Prop}
    (hR : η[i]? = some (.rel R)) {ts : List String} (hRts : R ts) : ∀ t ∈ ts, t ≠ "" := by
  obtain ⟨hlen, hget⟩ := sat_get S.ctx η (schema_ctx_vars S) hη
  obtain ⟨v, hv, hsem⟩ := hget i x _ hi
  rw [hR] at hv; cases hv
  simp only [IdxSort.sem_pred_rel] at hsem
  have hts : ts.length = sig.arity := by
    simpa [PredSig.arity, PredSig.sorts] using forall₂_length (hsem ts hRts).1
  have hact := (locCheck_sound h hη hI hi hR hts).mp hRts
  have hI' : Ty.Mem (((List.range S.ctx.length).map SVal.decl).map (SVal.den η ts))
      (SClosure.denList η ts []) S.body (([] : List SArg).map (SArg.den η ts)) I := by
    rw [decls_den hlen.symm]; exact hI
  simp only [locCheck, hi] at h
  split at h
  · rename_i lvs σf δf τf hw
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq,
      List.mem_range] at h
    obtain ⟨⟨⟨-, hcover⟩, -⟩, -⟩ := h
    intro t ht
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨lv, hlv, hc⟩ := hcover m (by omega)
    have := walk_keys _ _ _ _ _ _ _ _ _ _ hw hI' hact lv hlv
    simpa [hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm] using this
  · simp at h

end Sound

/-! ## Searching for locations

The search is not trusted: it proposes path templates, and `locCheck` decides them. It explores the
body of a schema through records and dictionaries, giving the key of the dictionary at depth `ℓ`
the placeholder `.comp ℓ`. A dictionary guarded by `P(k₁, …, kₙ)`, where `k₁, …, kₙ` are distinct
keys that include every key on the path, is a candidate: its template replaces each placeholder by
the position of the key in `P`'s arguments. -/

/-- The dictionaries reachable from a type: the path to each (with placeholders), the names of
its keys by depth, its environment, and its guards. -/
def explore : Nat → List SVal → List SClosure → Ty → List Seg → List String → Nat →
    List (List Seg × List String × List SVal × List Formula)
  | 0, _, _, _, _, _, _ => []
  | n + 1, σ, δ, τ, path, names, ℓ =>
    match unfold n σ δ τ [] with
    | some (σ', δ', .record fs) =>
      fs.flatMap fun (l, τ') => explore n σ' δ' τ' (path ++ [.field l]) names ℓ
    | some (σ', δ', .dict x _ _ gs b) =>
      let env := .comp ℓ :: σ'
      let names := names ++ [x]
      (path ++ [.comp ℓ], names, env, gs) :: explore n env δ' b (path ++ [.comp ℓ]) names (ℓ + 1)
    | _ => []

/-- The template for a candidate, if `P(args)` fits it. -/
def template (path : List Seg) (args : List SVal) : Option (List Seg) :=
  let keys := args.filterMap fun | .comp ℓ => some ℓ | _ => none
  let levels := path.filterMap fun | .comp ℓ => some ℓ | _ => none
  if keys.length == args.length && keys.Nodup && levels.all (keys.contains ·) then
    some (path.map fun
      | .comp ℓ => .comp (keys.idxOf ℓ)
      | s => s)
  else none

/-- The candidate templates for the predicate `i`. -/
def candidates (S : Schema) (i : Nat) (fuel : Nat := defaultFuel) : List (List Seg) :=
  (explore fuel ((List.range S.ctx.length).map .decl) [] S.body [] [] 0).flatMap
    fun (path, _, env, gs) =>
    gs.filterMap fun
      | .app α =>
        match resolve env α with
        | some ⟨.decl j, args⟩ => if j == i then template path args else none
        | _ => none
      | .true => none

/-- The location of the predicate `i`: the first candidate that passes the check. -/
def _root_.SchemaTypes.Surface.Schema.locate (S : Schema) (i : Nat) : List Seg :=
  ((candidates S i).find? (locCheck S i)).getD []

/-- Every predicate of `S` is observable, at the location that `locate` finds. -/
def _root_.SchemaTypes.Surface.Schema.observable (S : Schema) : Bool :=
  (List.range S.ctx.length).all fun i => locCheck S i (S.locate i)

/-- **Observability.** If `S.observable`, then for every predicate `P` of `S`, in every database
that conforms to `S`, `P(ts)` holds exactly when a value is stored at or below the location of
`ts`. -/
theorem _root_.SchemaTypes.Surface.Schema.observe {S : Schema} (hS : S.observable = true) {η : Env} {I : Instance}
    (hη : η.Sat S.ctx) (hI : S.Conforms η I) {i : Nat} {x : String} {sig : PredSig}
    (hi : S.ctx[i]? = some (.var x (.pred sig))) {R : List String → Prop}
    (hR : η[i]? = some (.rel R)) {ts : List String} (hts : ts.length = sig.arity) :
    R ts ↔ I.Active (Seg.inst ts (S.locate i)) := by
  have hlt : i < S.ctx.length := by
    apply Classical.byContradiction; intro h
    rw [List.getElem?_eq_none (by omega)] at hi; cases hi
  have := List.all_eq_true.mp hS i (List.mem_range.mpr hlt)
  exact locCheck_sound this hη hI hi hR hts

/-- The components of a tuple in a predicate of an observable schema are nonempty strings. -/
theorem _root_.SchemaTypes.Surface.Schema.observe_nonempty {S : Schema} (hS : S.observable = true)
    {η : Env} {I : Instance} (hη : η.Sat S.ctx) (hI : S.Conforms η I) {i : Nat} {x : String}
    {sig : PredSig} (hi : S.ctx[i]? = some (.var x (.pred sig))) {R : List String → Prop}
    (hR : η[i]? = some (.rel R)) {ts : List String} (hRts : R ts) : ∀ t ∈ ts, t ≠ "" := by
  have hlt : i < S.ctx.length := by
    apply Classical.byContradiction; intro h
    rw [List.getElem?_eq_none (by omega)] at hi; cases hi
  exact locCheck_nonempty (List.all_eq_true.mp hS i (List.mem_range.mpr hlt)) hη hI hi hR hRts

/-! ## Explaining failures -/

section Explain

/-- The name of the predicate `i`. -/
def predName (S : Schema) (i : Nat) : String :=
  match S.ctx[i]? with
  | some (.var x _) => x
  | _ => s!"#{i}"

/-- A location, with the formals of the predicate for the components. -/
def showPath (formals : List String) (π : List Seg) : String :=
  let seg : Seg → String
    | .field l => "\"" ++ l ++ "\""
    | .comp m => formals.getD m s!"#{m}"
  match π with
  | .field g :: rest => if rest.isEmpty then s!"^{g}" else s!"^{g}({",".intercalate (rest.map seg)})"
  | _ => s!"({",".intercalate (π.map seg)})"

def showSVal (S : Schema) (formals : List String) : SVal → String
  | .decl j => predName S j
  | .comp m => formals.getD m s!"#{m}"
  | .lit s => "\"" ++ s ++ "\""

def showSApp (S : Schema) (formals : List String) (a : SApp) : String :=
  s!"{showSVal S formals a.head}({", ".intercalate (a.args.map (showSVal S formals))})"

/-- The prefix of `π` up to and including its `j`-th key. -/
def prefixToKey : List Seg → Nat → List Seg
  | [], _ => []
  | .field l :: π, j => .field l :: prefixToKey π j
  | .comp m :: _, 0 => [.comp m]
  | .comp m :: π, j + 1 => .comp m :: prefixToKey π j

/-- Why the template `π` does not locate the predicate `i`. -/
def explain (S : Schema) (i : Nat) (π : List Seg) (fuel : Nat := defaultFuel) : String :=
  match S.ctx[i]? with
  | some (.var P (.pred sig)) =>
    let k := S.ctx.length
    let n := sig.arity
    let formals := sig.formals.map Prod.fst
    let E := predApp i n :: sig.reqs.filterMap (resolve (reqEnv k i n))
    match walk fuel ((List.range k).map .decl) [] S.body π with
    | some (lvs, σf, δf, τf) =>
      let at_ (j : Nat) := showPath formals (prefixToKey π j)
      let bad := (lvs.zipIdx.filterMap fun (lv, j) =>
        if lv.mode != .total then
          some s!"the dictionary at {at_ j} is a subset dictionary (written with `in`), so it \
            need not have an entry for every tuple of {P}"
        else if !(decide (lv.comp < n) && StrSort.le (sig.sorts.getD lv.comp .str) lv.sort) then
          some s!"the key sort of the dictionary at {at_ j} does not admit every value of \
            {formals.getD lv.comp "?"}"
        else
          (lv.guards.find? (fun φ => !guardOk E lv.env φ)).map fun φ =>
            let g := match φ with
              | .app α => (resolve lv.env α).map (showSApp S formals) |>.getD "a guard"
              | .true => "true"
            s!"the guard {g} of the dictionary at {at_ j} does not follow from \
              {showSApp S formals (predApp i n)} and the requirements of {P}")
      match bad with
      | b :: _ => b
      | [] =>
        if !pop fuel σf δf τf then
          s!"the values of the dictionary at {showPath formals π} are not populated, so an entry \
            may store nothing"
        else "the location could not be checked"
    | none => "the location could not be checked"
  | _ => "it is not a predicate"

/-- Why no dictionary can serve as the location of the predicate `i`. -/
def unlocated (S : Schema) (i : Nat) : String :=
  let P := predName S i
  let uses := (explore defaultFuel ((List.range S.ctx.length).map .decl) [] S.body [] [] 0).filterMap
    fun (path, names, env, gs) =>
      gs.findSome? fun
        | .app α =>
          match resolve env α with
          | some ⟨.decl j, args⟩ => if j == i then some (path, names, args) else none
          | _ => none
        | .true => none
  match uses with
  | [] => s!"no dictionary is guarded by {P}"
  | (path, names, args) :: _ =>
    let loc := showPath names (path.map fun | .comp ℓ => .comp ℓ | s => s)
    let keys := args.filterMap fun | .comp ℓ => some ℓ | _ => none
    let missing := (List.range names.length).filter (!keys.contains ·)
    if missing.isEmpty then
      s!"the dictionary at {loc} is guarded by {P}, but not with distinct keys as its arguments"
    else
      s!"the dictionary at {loc} is guarded by {P}, but its location also depends on \
        {", ".intercalate (missing.map (names.getD · "?"))}, which {P} does not determine"

/-- The predicate `i` and its location, as in `CardId at ^customers(cust,"card",card)`. -/
def _root_.SchemaTypes.Surface.Schema.showLocation (S : Schema) (i : Nat) : String :=
  let formals := match S.ctx[i]? with
    | some (.var _ (.pred sig)) => sig.formals.map Prod.fst
    | _ => []
  s!"{predName S i} at {showPath formals (S.locate i)}"

/-- Check that every predicate of `S` is observable, explaining the first that is not. -/
def observableCheck (S : Schema) : Except String Unit :=
  (List.range S.ctx.length).forM fun i => do
    unless locCheck S i (S.locate i) do
      let reason := match candidates S i with
        | [] => unlocated S i
        | π :: _ => explain S i π
      throw s!"{predName S i} is not observable: {reason}"

end Explain

end SchemaTypes.Surface.Obs
