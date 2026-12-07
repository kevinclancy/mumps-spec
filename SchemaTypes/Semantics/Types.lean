import SchemaTypes.Util
import SchemaTypes.Surface.Context
import SchemaTypes.Semantics.Instance

/-!
# Semantics of types

`Ty.Mem η δ τ args I` says that the instance `I` belongs to the denotation of the type `τ`,
applied to the arguments `args`, where

* `η : Env` gives a value to each index variable: a string, or a relation on strings for a
  predicate variable. It is a list aligned with the `var` entries of the sort context, innermost
  first. Hypotheses occupy no entry, just as they occupy no de Bruijn index.
* `δ : List Closure` gives each type variable its definition, together with the environments in
  which that definition is to be read. Because a closure keeps its own environments, nothing is
  ever substituted or shifted.
* `args` are the arguments that the type is applied to, outermost first.

The semantics is defined directly on all types, without normalizing them first. An application
pushes its argument onto `args`, and an abstraction pops it. A proof abstraction is transparent,
because proofs are irrelevant: a well-kinded application only reaches one after the context has
discharged its proposition (rule `D-Prf`).

Proper types denote sets of instances. The clauses follow `doc/sections/mumps.tex`. The keys of a
dictionary satisfy its guards. A *total* dictionary must also cover every string that satisfies
its guards: each has a value of the value type, which may be the empty instance. A *subset*
dictionary covers only the keys present. There are no unions, so membership involves no
existential choice of predicates: every predicate is interpreted by `η`.

A schema denotes, for each interpretation `η` of its predicates, the set of instances that belong
to its body: `S.Conforms η I`. The predicates are parameters, interpreted from outside.

`Ty.Mem` is an inductive relation. The `simp` lemmas `Ty.Mem.var_iff`, `Ty.Mem.dict_nil`, … unfold
it one type former at a time, so `simp` turns the membership of an instance in a concrete schema
into an ordinary formula.
-/

namespace SchemaTypes.Surface

/-! ## Index level -/

/-- The value of an index variable: a string, or a relation on strings. -/
inductive Val where
  | str (s : String)
  | rel (R : List String → Prop)

/-- Index environments, innermost variable first. -/
abbrev Env := List Val

/-- The strings of a string sort. -/
def StrSort.Admits : StrSort → String → Prop
  | .str, _ => True
  | .strPlus, s => s ≠ ""
  | .lit t, s => s = t

@[simp] theorem StrSort.admits_str (s : String) : StrSort.str.Admits s := trivial
@[simp] theorem StrSort.admits_strPlus (s : String) : StrSort.strPlus.Admits s ↔ s ≠ "" := Iff.rfl
@[simp] theorem StrSort.admits_lit (t s : String) : (StrSort.lit t).Admits s ↔ s = t := Iff.rfl

/-- The value of an atom. -/
def Atom.val (η : Env) : Atom → Option Val
  | .var i => η[i]?
  | .lit s => some (.str s)

/-- The strings denoted by a list of atoms, if they all denote strings. -/
def Atom.strs (η : Env) : List Atom → Option (List String)
  | [] => some []
  | e :: es =>
    match e.val η, Atom.strs η es with
    | some (.str s), some ss => some (s :: ss)
    | _, _ => none

/-- `η ⊨ P(e₁, …, eₙ)`. -/
def PredApp.Holds (η : Env) (α : PredApp) : Prop :=
  match α.head.val η, Atom.strs η α.args with
  | some (.rel R), some ts => R ts
  | _, _ => False

/-- `η ⊨ φ`. -/
def Formula.Holds (η : Env) : Formula → Prop
  | .true => True
  | .app α => α.Holds η

/-- `v ∈ ⟦q⟧η`. A relation belongs to a predicate sort when each tuple in it has the sorts of the
formals and satisfies the requirements of the signature. -/
def IdxSort.Sem (η : Env) : IdxSort → Val → Prop
  | .str c, .str s => c.Admits s
  | .pred S, .rel R => ∀ ts, R ts →
      Forall₂ (fun s c => StrSort.Admits c s) ts S.sorts ∧
      ∀ r ∈ S.reqs, r.Holds (ts.map .str ++ η)
  | _, _ => False

/-- `η ⊨ Ω`: each variable's value lies in its sort, and each hypothesis holds. -/
def Env.Sat : Env → Ctx → Prop
  | [], [] => True
  | η, .hyp φ :: Ω => Env.Sat η Ω ∧ φ.Holds η
  | v :: η, .var _ q :: Ω => Env.Sat η Ω ∧ q.Sem η v
  | _, _ => False

/-! ## Types -/

/-- The definition of a type variable, with the environments in which it is to be read. -/
inductive Closure where
  | mk (ty : Ty) (env : Env) (tenv : List Closure)

/-- An argument of an application: an index, or a type. -/
inductive Arg where
  | idx (v : Val)
  | ty (c : Closure)

/-- The strings that a dictionary of mode `m`, whose instance is `I`, must cover (among those that
satisfy its guards): all of them, if it is total, and only the keys present, if it is a subset
dictionary. -/
def DictMode.Covers : DictMode → Instance → String → Prop
  | .total, _, _ => True
  | .subset, I, t => (I.sub t).Nonempty

@[simp] theorem DictMode.covers_total {I t} : DictMode.total.Covers I t := trivial
@[simp] theorem DictMode.covers_subset {I t} :
    DictMode.subset.Covers I t ↔ (I.sub t).Nonempty := Iff.rfl

/-- `I ∈ ⟦τ⟧_{η,δ}(args)`. See the module documentation. -/
inductive Ty.Mem : Env → List Closure → Ty → List Arg → Instance → Prop
  /-- A type variable denotes its definition. -/
  | var {η δ X τ η' δ' args I} :
      δ[X]? = some (.mk τ η' δ') → Ty.Mem η' δ' τ args I → Ty.Mem η δ (.var X) args I
  /-- A dictionary: no value at the root; every key is a nonempty string (MUMPS has no empty
  subscripts) that satisfies the guards; and every string that satisfies the guards and that the
  dictionary must cover maps to a member of the value type.
  For a total dictionary that is every string that satisfies the guards; for a subset dictionary,
  every key present. -/
  | dict {η δ x c m gs τ I} :
      I [] = none →
      (∀ t, (I.sub t).Nonempty → t ≠ "" ∧ c.Admits t ∧ ∀ φ ∈ gs, φ.Holds (.str t :: η)) →
      (∀ t, c.Admits t → (∀ φ ∈ gs, φ.Holds (.str t :: η)) → m.Covers I t →
        Ty.Mem (.str t :: η) δ τ [] (I.sub t)) →
      Ty.Mem η δ (.dict x c m gs τ) [] I
  /-- A record: no value at the root; every key is a label; and each field is a member of its
  type. -/
  | record {η δ fs I} :
      I [] = none →
      (∀ t, (I.sub t).Nonempty → t ∈ fs.map Prod.fst) →
      (∀ f ∈ fs, Ty.Mem η δ f.2 [] (I.sub f.1)) →
      Ty.Mem η δ (.record fs) [] I
  /-- A refinement: one string of the sort, satisfying the formula, stored at the root. -/
  | refine {η δ x c φ s} :
      c.Admits s → φ.Holds (.str s :: η) → Ty.Mem η δ (.refine x c φ) [] (Instance.leaf s)
  | ilam {η δ x q τ v args I} :
      q.Sem η v → Ty.Mem (v :: η) δ τ args I → Ty.Mem η δ (.ilam x q τ) (.idx v :: args) I
  /-- Proofs are irrelevant, so a proof abstraction is transparent. -/
  | plam {η δ φ τ args I} : Ty.Mem η δ τ args I → Ty.Mem η δ (.plam φ τ) args I
  | tlam {η δ X κ τ c args I} :
      Ty.Mem η (c :: δ) τ args I → Ty.Mem η δ (.tlam X κ τ) (.ty c :: args) I
  | tapp {η δ τ σ args I} :
      Ty.Mem η δ τ (.ty (.mk σ η δ) :: args) I → Ty.Mem η δ (.tapp τ σ) args I
  | iapp {η δ τ e v args I} :
      e.val η = some v → Ty.Mem η δ τ (.idx v :: args) I → Ty.Mem η δ (.iapp τ e) args I
  | tlet {η δ X τ σ args I} :
      Ty.Mem η (.mk τ η δ :: δ) σ args I → Ty.Mem η δ (.tlet X τ σ) args I

/-- Membership in the denotation of a closure. -/
def Closure.Mem (c : Closure) (args : List Arg) (I : Instance) : Prop :=
  match c with
  | .mk τ η δ => Ty.Mem η δ τ args I

@[simp] theorem Closure.mem_mk {τ η δ args I} :
    Closure.Mem (.mk τ η δ) args I ↔ Ty.Mem η δ τ args I := Iff.rfl

/-! ## Unfolding lemmas -/

namespace Ty.Mem

variable {η : Env} {δ : List Closure} {args : List Arg} {I : Instance}

@[simp] theorem var_iff {X : Nat} :
    Ty.Mem η δ (.var X) args I ↔ ∃ c, δ[X]? = some c ∧ c.Mem args I := by
  constructor
  · intro h; cases h with | var h₁ h₂ => exact ⟨_, h₁, h₂⟩
  · rintro ⟨⟨τ, η', δ'⟩, h₁, h₂⟩; exact .var h₁ h₂

@[simp] theorem dict_nil {x c m gs τ} :
    Ty.Mem η δ (.dict x c m gs τ) [] I ↔
      I [] = none ∧
      (∀ t, (I.sub t).Nonempty → t ≠ "" ∧ c.Admits t ∧ ∀ φ ∈ gs, φ.Holds (.str t :: η)) ∧
      (∀ t, c.Admits t → (∀ φ ∈ gs, φ.Holds (.str t :: η)) → m.Covers I t →
        Ty.Mem (.str t :: η) δ τ [] (I.sub t)) := by
  constructor
  · intro h; cases h with | dict h₁ h₂ h₃ => exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩; exact .dict h₁ h₂ h₃

@[simp] theorem dict_cons {x c m gs τ a} : Ty.Mem η δ (.dict x c m gs τ) (a :: args) I ↔ False :=
  ⟨nofun, False.elim⟩

@[simp] theorem record_nil {fs} :
    Ty.Mem η δ (.record fs) [] I ↔
      I [] = none ∧ (∀ t, (I.sub t).Nonempty → t ∈ fs.map Prod.fst) ∧
      ∀ f ∈ fs, Ty.Mem η δ f.2 [] (I.sub f.1) := by
  constructor
  · intro h; cases h with | record h₁ h₂ h₃ => exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩; exact .record h₁ h₂ h₃

@[simp] theorem record_cons {fs a} : Ty.Mem η δ (.record fs) (a :: args) I ↔ False :=
  ⟨nofun, False.elim⟩

@[simp] theorem refine_nil {x c φ} :
    Ty.Mem η δ (.refine x c φ) [] I ↔
      ∃ s, I = Instance.leaf s ∧ c.Admits s ∧ φ.Holds (.str s :: η) := by
  constructor
  · intro h; cases h with | refine h₁ h₂ => exact ⟨_, rfl, h₁, h₂⟩
  · rintro ⟨s, rfl, h₁, h₂⟩; exact .refine h₁ h₂

@[simp] theorem refine_cons {x c φ a} : Ty.Mem η δ (.refine x c φ) (a :: args) I ↔ False :=
  ⟨nofun, False.elim⟩

@[simp] theorem ilam_idx {x q τ v} :
    Ty.Mem η δ (.ilam x q τ) (.idx v :: args) I ↔ q.Sem η v ∧ Ty.Mem (v :: η) δ τ args I := by
  constructor
  · intro h; cases h with | ilam h₁ h₂ => exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩; exact .ilam h₁ h₂

@[simp] theorem ilam_nil {x q τ} : Ty.Mem η δ (.ilam x q τ) [] I ↔ False := ⟨nofun, False.elim⟩

@[simp] theorem ilam_ty {x q τ c} : Ty.Mem η δ (.ilam x q τ) (.ty c :: args) I ↔ False :=
  ⟨nofun, False.elim⟩

@[simp] theorem plam_iff {φ τ} : Ty.Mem η δ (.plam φ τ) args I ↔ Ty.Mem η δ τ args I := by
  constructor
  · intro h; cases h with | plam h => exact h
  · exact .plam

@[simp] theorem tlam_ty {X κ τ c} :
    Ty.Mem η δ (.tlam X κ τ) (.ty c :: args) I ↔ Ty.Mem η (c :: δ) τ args I := by
  constructor
  · intro h; cases h with | tlam h => exact h
  · exact .tlam

@[simp] theorem tlam_nil {X κ τ} : Ty.Mem η δ (.tlam X κ τ) [] I ↔ False := ⟨nofun, False.elim⟩

@[simp] theorem tlam_idx {X κ τ v} : Ty.Mem η δ (.tlam X κ τ) (.idx v :: args) I ↔ False :=
  ⟨nofun, False.elim⟩

@[simp] theorem tapp_iff {τ σ} :
    Ty.Mem η δ (.tapp τ σ) args I ↔ Ty.Mem η δ τ (.ty (.mk σ η δ) :: args) I := by
  constructor
  · intro h; cases h with | tapp h => exact h
  · exact .tapp

@[simp] theorem iapp_iff {τ e} :
    Ty.Mem η δ (.iapp τ e) args I ↔ ∃ v, e.val η = some v ∧ Ty.Mem η δ τ (.idx v :: args) I := by
  constructor
  · intro h; cases h with | iapp h₁ h₂ => exact ⟨_, h₁, h₂⟩
  · rintro ⟨v, h₁, h₂⟩; exact .iapp h₁ h₂

@[simp] theorem tlet_iff {X τ σ} :
    Ty.Mem η δ (.tlet X τ σ) args I ↔ Ty.Mem η (.mk τ η δ :: δ) σ args I := by
  constructor
  · intro h; cases h with | tlet h => exact h
  · exact .tlet

end Ty.Mem

/-! ## Schemas -/

/-- `I` conforms to the schema `S` when the predicates of `S` are interpreted by `η`. -/
def Schema.Conforms (S : Schema) (η : Env) (I : Instance) : Prop := Ty.Mem η [] S.body [] I

/-! ## Evaluation lemmas -/

@[simp] theorem Atom.val_var (η : Env) (i : Nat) : (Atom.var i).val η = η[i]? := rfl
@[simp] theorem Atom.val_lit (η : Env) (s : String) : (Atom.lit s).val η = some (.str s) := rfl

@[simp] theorem Atom.strs_nil (η : Env) : Atom.strs η [] = some [] := rfl
@[simp] theorem Atom.strs_cons (η : Env) (e : Atom) (es : List Atom) :
    Atom.strs η (e :: es) =
      match e.val η, Atom.strs η es with
      | some (.str s), some ss => some (s :: ss)
      | _, _ => none := rfl

@[simp] theorem Formula.holds_true (η : Env) : Formula.true.Holds η := trivial
@[simp] theorem Formula.holds_app (η : Env) (α : PredApp) :
    (Formula.app α).Holds η ↔ α.Holds η := Iff.rfl

@[simp] theorem PredApp.holds_mk (η : Env) (h : Atom) (args : List Atom) :
    PredApp.Holds η ⟨h, args⟩ ↔
      match h.val η, Atom.strs η args with
      | some (.rel R), some ts => R ts
      | _, _ => False := Iff.rfl

@[simp] theorem IdxSort.sem_str {η : Env} {c : StrSort} {v : Val} :
    (IdxSort.str c).Sem η v ↔ ∃ s, v = .str s ∧ c.Admits s := by
  cases v <;> simp [IdxSort.Sem]

@[simp] theorem IdxSort.sem_pred {η : Env} {S : PredSig} {v : Val} :
    (IdxSort.pred S).Sem η v ↔ ∃ R, v = .rel R ∧ ∀ ts, R ts →
      Forall₂ (fun s c => StrSort.Admits c s) ts S.sorts ∧
      ∀ r ∈ S.reqs, r.Holds (ts.map .str ++ η) := by
  cases v <;> simp [IdxSort.Sem]

@[simp] theorem Env.sat_nil {η : Env} : Env.Sat η [] ↔ η = [] := by
  cases η <;> simp [Env.Sat]

@[simp] theorem Env.sat_var {η : Env} {x : String} {q : IdxSort} {Ω : Ctx} :
    Env.Sat η (.var x q :: Ω) ↔ ∃ v η', η = v :: η' ∧ Env.Sat η' Ω ∧ q.Sem η' v := by
  cases η with
  | nil => simp [Env.Sat]
  | cons v η =>
    simp only [Env.Sat, List.cons.injEq]
    exact ⟨fun h => ⟨v, η, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨h₁, h₂⟩, h⟩ => h₁ ▸ h₂ ▸ h⟩

@[simp high] theorem Env.sat_cons_var {v : Val} {η : Env} {x : String} {q : IdxSort} {Ω : Ctx} :
    Env.Sat (v :: η) (.var x q :: Ω) ↔ Env.Sat η Ω ∧ q.Sem η v := Iff.rfl

@[simp high] theorem IdxSort.sem_pred_rel {η : Env} {S : PredSig} {R : List String → Prop} :
    (IdxSort.pred S).Sem η (.rel R) ↔ ∀ ts, R ts →
      Forall₂ (fun s c => StrSort.Admits c s) ts S.sorts ∧
      ∀ r ∈ S.reqs, r.Holds (ts.map .str ++ η) := Iff.rfl

@[simp] theorem Env.sat_hyp {η : Env} {φ : Formula} {Ω : Ctx} :
    Env.Sat η (.hyp φ :: Ω) ↔ Env.Sat η Ω ∧ φ.Holds η := by
  cases η <;> simp [Env.Sat]

@[simp] theorem Forall₂.nil_iff {R : α → β → Prop} : Forall₂ R [] [] ↔ True :=
  ⟨fun _ => trivial, fun _ => .nil⟩

@[simp] theorem Forall₂.cons_iff {R : α → β → Prop} {a : α} {as : List α} {b : β} {bs : List β} :
    Forall₂ R (a :: as) (b :: bs) ↔ R a b ∧ Forall₂ R as bs :=
  ⟨fun h => by cases h; constructor <;> assumption, fun ⟨h₁, h₂⟩ => .cons h₁ h₂⟩

@[simp] theorem Forall₂.nil_cons_iff {R : α → β → Prop} {b : β} {bs : List β} :
    Forall₂ R [] (b :: bs) ↔ False := ⟨nofun, False.elim⟩

@[simp] theorem Forall₂.cons_nil_iff {R : α → β → Prop} {a : α} {as : List α} :
    Forall₂ R (a :: as) [] ↔ False := ⟨nofun, False.elim⟩

/-- Add the tuple `ts` to the relation of the index variable `i`. Used to state how a command
changes the interpretation of a predicate. -/
def Env.addTuple : Env → Nat → List String → Env
  | [], _, _ => []
  | .rel R :: η, 0, ts => .rel (fun us => R us ∨ us = ts) :: η
  | .str s :: η, 0, _ => .str s :: η
  | v :: η, i + 1, ts => v :: Env.addTuple η i ts

/-- Remove the tuple `ts` from the relation of the index variable `i`. -/
def Env.removeTuple : Env → Nat → List String → Env
  | [], _, _ => []
  | .rel R :: η, 0, ts => .rel (fun us => R us ∧ us ≠ ts) :: η
  | .str s :: η, 0, _ => .str s :: η
  | v :: η, i + 1, ts => v :: Env.removeTuple η i ts

end SchemaTypes.Surface
