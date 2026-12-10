import SchemaTypes.Util
import SchemaTypes.Surface.Context
import SchemaTypes.Semantics.Instance

/-!
# Semantics of types

`Ty.Mem ρ η δ τ args I` says that the instance `I` belongs to the denotation of the type `τ`,
applied to the arguments `args`, where

* `ρ : Interp` interprets the declared predicates (`Atom.glob`): a relation on strings for each,
  in declaration order. It is fixed for a whole schema.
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
existential choice of predicates: every declared predicate is interpreted by `ρ`.

A schema denotes, for each interpretation `ρ` of its predicates, the set of instances that belong
to its body: `S.Conforms ρ I`. The predicates are parameters, interpreted from outside, and
`ρ.Sat S.preds` says that `ρ` respects their signatures: every tuple of a declared predicate has
the sorts of its formals and satisfies its requirements. A predicate *variable* is read more weakly
(`IdxSort.Sem`): its sorts are a domain, outside which it is unconstrained.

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

/-- Interpretations of the declared predicates, in declaration order. -/
abbrev Interp := List (List String → Prop)

/-- The relation of the declared predicate `i`. An undeclared predicate is empty; a well-kinded
schema mentions none. -/
def Interp.get (ρ : Interp) (i : Nat) : List String → Prop := ρ.getD i fun _ => False

/-- The strings of a string sort, as lists of characters. -/
inductive StrSort.Matches : StrSort → List Char → Prop
  | str : StrSort.Matches .str l
  | strPlus : l ≠ [] → StrSort.Matches .strPlus l
  | lit : l = s.toList → StrSort.Matches (.lit s) l
  /-- The last field of a tuple. -/
  | field : StrSort.Matches c l → StrSort.Matches (.tuple x c []) l
  /-- A field of a tuple, its delimiter, and the rest of the tuple. -/
  | tuple : StrSort.Matches c l₁ → StrSort.Matches (.tuple y e r) l₂ → l = l₁ ++ δ :: l₂ →
      StrSort.Matches (.tuple x c ((δ, y, e) :: r)) l
  | union : a ∈ alts → StrSort.Matches a l → StrSort.Matches (.union alts) l
  | without : StrSort.Matches c l → (∀ ch ∈ cs, ch ∉ l) → StrSort.Matches (.without c cs) l

/-- The strings of a string sort. -/
def StrSort.Admits (c : StrSort) (s : String) : Prop := c.Matches s.toList

@[simp] theorem StrSort.admits_str (s : String) : StrSort.str.Admits s := .str
@[simp] theorem StrSort.admits_strPlus (s : String) : StrSort.strPlus.Admits s ↔ s ≠ "" :=
  ⟨fun h => by cases h with | strPlus h => exact mt String.toList_eq_nil_iff.mpr h,
   fun h => .strPlus (mt String.toList_eq_nil_iff.mp h)⟩
@[simp] theorem StrSort.admits_lit (t s : String) : (StrSort.lit t).Admits s ↔ s = t :=
  ⟨fun h => by cases h with | lit h => exact String.toList_inj.mp h,
   fun h => .lit (h ▸ rfl)⟩

/-- The value of an atom. -/
def Atom.val (ρ : Interp) (η : Env) : Atom → Option Val
  | .var i => η[i]?
  | .glob i => some (.rel (ρ.get i))
  | .lit s => some (.str s)

/-- The strings denoted by a list of atoms, if they all denote strings. -/
def Atom.strs (ρ : Interp) (η : Env) : List Atom → Option (List String)
  | [] => some []
  | e :: es =>
    match e.val ρ η, Atom.strs ρ η es with
    | some (.str s), some ss => some (s :: ss)
    | _, _ => none

/-- `ρ; η ⊨ P(e₁, …, eₙ)`. -/
def PredApp.Holds (ρ : Interp) (η : Env) (α : PredApp) : Prop :=
  match α.head.val ρ η, Atom.strs ρ η α.args with
  | some (.rel R), some ts => R ts
  | _, _ => False

/-- `ρ; η ⊨ φ`. -/
def Formula.Holds (ρ : Interp) (η : Env) : Formula → Prop
  | .true => True
  | .app α => α.Holds ρ η

/-- The *domain* of a signature: the tuples whose components lie in the sorts of the formals. -/
def PredSig.Dom (S : PredSig) (ts : List String) : Prop :=
  Forall₂ (fun s c => StrSort.Admits c s) ts S.sorts

/-- The tuples `ts` and `us` agree at the positions `is`. -/
def Agree (is : List Nat) (ts us : List String) : Prop := ∀ i ∈ is, ts[i]? = us[i]?

/-- The relation `R` satisfies the functional dependency `fd` on the tuples in `D`: two tuples of
`R` in `D` that agree on `fd.lhs` agree on `fd.rhs`. -/
def FunDep.Holds (D R : List String → Prop) (fd : FunDep) : Prop :=
  ∀ ts us, D ts → D us → R ts → R us → Agree fd.lhs ts us → Agree fd.rhs ts us

/-- The relation `R` satisfies the functional dependencies of `S` on the domain of `S`. -/
def PredSig.Functional (S : PredSig) (R : List String → Prop) : Prop :=
  ∀ fd ∈ S.fds, fd.Holds S.Dom R

/-- `v ∈ ⟦q⟧_{ρ,η}`. The sorts of the formals of a predicate sort are its *domain*: the strings it
may be applied to. A relation belongs to the sort when each tuple of it in the domain satisfies the
requirements of the signature, and its tuples in the domain satisfy the functional dependencies.
Tuples outside the domain are unconstrained, because no well-kinded application reaches them. This
is the reading under which rule `Q-Pred` (contravariant in the string sorts) is sound: a predicate
on `str` may be passed where one on `"a"` is expected.

The declared predicates of a schema are read more strongly (`Interp.Sat`): every tuple of their
relation lies in the domain. -/
def IdxSort.Sem (ρ : Interp) (η : Env) : IdxSort → Val → Prop
  | .str c, .str s => c.Admits s
  | .pred S, .rel R => (∀ ts, S.Dom ts → R ts → ∀ r ∈ S.reqs, r.Holds ρ (ts.map .str ++ η)) ∧
      S.Functional R
  | _, _ => False

/-- `ρ; η ⊨ Ω`: each variable's value lies in its sort, and each hypothesis holds. -/
def Env.Sat (ρ : Interp) : Env → Ctx → Prop
  | [], [] => True
  | η, .hyp φ :: Ω => Env.Sat ρ η Ω ∧ φ.Holds ρ η
  | v :: η, .var _ q :: Ω => Env.Sat ρ η Ω ∧ q.Sem ρ η v
  | _, _ => False

/-- The relation `R` respects the signature `S`: each tuple of `R` has the sorts of the formals and
satisfies the requirements, and `R` satisfies the functional dependencies. -/
def PredSig.Respects (ρ : Interp) (S : PredSig) (R : List String → Prop) : Prop :=
  (∀ ts, R ts → Forall₂ (fun s c => StrSort.Admits c s) ts S.sorts ∧
    ∀ r ∈ S.reqs, r.Holds ρ (ts.map .str)) ∧ S.Functional R

/-- `ρ ⊨ Δ`: `ρ` interprets each declared predicate by a relation that respects its signature.
A signature mentions only the predicates declared before it, so their interpretations are read
from `ρ` itself. -/
def Interp.Sat (ρ : Interp) (Δ : PCtx) : Prop :=
  Forall₂ (fun R d => d.2.Respects ρ R) ρ Δ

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

/-- `I ∈ ⟦τ⟧_{ρ,η,δ}(args)`. See the module documentation. -/
inductive Ty.Mem (ρ : Interp) : Env → List Closure → Ty → List Arg → Instance → Prop
  /-- A type variable denotes its definition. -/
  | var {η δ X τ η' δ' args I} :
      δ[X]? = some (.mk τ η' δ') → Ty.Mem ρ η' δ' τ args I → Ty.Mem ρ η δ (.var X) args I
  /-- A dictionary: no value at the root; every key is a nonempty string (MUMPS has no empty
  subscripts) that satisfies the guards; and every string that satisfies the guards and that the
  dictionary must cover maps to a member of the value type.
  For a total dictionary that is every string that satisfies the guards; for a subset dictionary,
  every key present. -/
  | dict {η δ x c m gs τ I} :
      I [] = none →
      (∀ t, (I.sub t).Nonempty → t ≠ "" ∧ c.Admits t ∧ ∀ φ ∈ gs, φ.Holds ρ (.str t :: η)) →
      (∀ t, c.Admits t → (∀ φ ∈ gs, φ.Holds ρ (.str t :: η)) → m.Covers I t →
        Ty.Mem ρ (.str t :: η) δ τ [] (I.sub t)) →
      Ty.Mem ρ η δ (.dict x c m gs τ) [] I
  /-- A record: no value at the root; every key is a label; and each field is a member of its
  type. -/
  | record {η δ fs I} :
      I [] = none →
      (∀ t, (I.sub t).Nonempty → t ∈ fs.map Prod.fst) →
      (∀ f ∈ fs, Ty.Mem ρ η δ f.2 [] (I.sub f.1)) →
      Ty.Mem ρ η δ (.record fs) [] I
  /-- A refinement: one string of the sort, satisfying the formula, stored at the root. -/
  | refine {η δ x c φ s} :
      c.Admits s → φ.Holds ρ (.str s :: η) → Ty.Mem ρ η δ (.refine x c φ) [] (Instance.leaf s)
  | ilam {η δ x q τ v args I} :
      q.Sem ρ η v → Ty.Mem ρ (v :: η) δ τ args I → Ty.Mem ρ η δ (.ilam x q τ) (.idx v :: args) I
  /-- Proofs are irrelevant, so a proof abstraction is transparent. -/
  | plam {η δ φ τ args I} : Ty.Mem ρ η δ τ args I → Ty.Mem ρ η δ (.plam φ τ) args I
  | tlam {η δ X κ τ c args I} :
      Ty.Mem ρ η (c :: δ) τ args I → Ty.Mem ρ η δ (.tlam X κ τ) (.ty c :: args) I
  | tapp {η δ τ σ args I} :
      Ty.Mem ρ η δ τ (.ty (.mk σ η δ) :: args) I → Ty.Mem ρ η δ (.tapp τ σ) args I
  | iapp {η δ τ e v args I} :
      e.val ρ η = some v → Ty.Mem ρ η δ τ (.idx v :: args) I → Ty.Mem ρ η δ (.iapp τ e) args I
  | tlet {η δ X τ σ args I} :
      Ty.Mem ρ η (.mk τ η δ :: δ) σ args I → Ty.Mem ρ η δ (.tlet X τ σ) args I

/-- Membership in the denotation of a closure. -/
def Closure.Mem (c : Closure) (ρ : Interp) (args : List Arg) (I : Instance) : Prop :=
  match c with
  | .mk τ η δ => Ty.Mem ρ η δ τ args I

@[simp] theorem Closure.mem_mk {ρ τ η δ args I} :
    Closure.Mem (.mk τ η δ) ρ args I ↔ Ty.Mem ρ η δ τ args I := Iff.rfl

/-! ## Unfolding lemmas -/

namespace Ty.Mem

variable {ρ : Interp} {η : Env} {δ : List Closure} {args : List Arg} {I : Instance}

@[simp] theorem var_iff {X : Nat} :
    Ty.Mem ρ η δ (.var X) args I ↔ ∃ c, δ[X]? = some c ∧ c.Mem ρ args I := by
  constructor
  · intro h; cases h with | var h₁ h₂ => exact ⟨_, h₁, h₂⟩
  · rintro ⟨⟨τ, η', δ'⟩, h₁, h₂⟩; exact .var h₁ h₂

@[simp] theorem dict_nil {x c m gs τ} :
    Ty.Mem ρ η δ (.dict x c m gs τ) [] I ↔
      I [] = none ∧
      (∀ t, (I.sub t).Nonempty → t ≠ "" ∧ c.Admits t ∧ ∀ φ ∈ gs, φ.Holds ρ (.str t :: η)) ∧
      (∀ t, c.Admits t → (∀ φ ∈ gs, φ.Holds ρ (.str t :: η)) → m.Covers I t →
        Ty.Mem ρ (.str t :: η) δ τ [] (I.sub t)) := by
  constructor
  · intro h; cases h with | dict h₁ h₂ h₃ => exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩; exact .dict h₁ h₂ h₃

@[simp] theorem dict_cons {x c m gs τ a} : Ty.Mem ρ η δ (.dict x c m gs τ) (a :: args) I ↔ False :=
  ⟨nofun, False.elim⟩

@[simp] theorem record_nil {fs} :
    Ty.Mem ρ η δ (.record fs) [] I ↔
      I [] = none ∧ (∀ t, (I.sub t).Nonempty → t ∈ fs.map Prod.fst) ∧
      ∀ f ∈ fs, Ty.Mem ρ η δ f.2 [] (I.sub f.1) := by
  constructor
  · intro h; cases h with | record h₁ h₂ h₃ => exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩; exact .record h₁ h₂ h₃

@[simp] theorem record_cons {fs a} : Ty.Mem ρ η δ (.record fs) (a :: args) I ↔ False :=
  ⟨nofun, False.elim⟩

@[simp] theorem refine_nil {x c φ} :
    Ty.Mem ρ η δ (.refine x c φ) [] I ↔
      ∃ s, I = Instance.leaf s ∧ c.Admits s ∧ φ.Holds ρ (.str s :: η) := by
  constructor
  · intro h; cases h with | refine h₁ h₂ => exact ⟨_, rfl, h₁, h₂⟩
  · rintro ⟨s, rfl, h₁, h₂⟩; exact .refine h₁ h₂

@[simp] theorem refine_cons {x c φ a} : Ty.Mem ρ η δ (.refine x c φ) (a :: args) I ↔ False :=
  ⟨nofun, False.elim⟩

@[simp] theorem ilam_idx {x q τ v} :
    Ty.Mem ρ η δ (.ilam x q τ) (.idx v :: args) I ↔ q.Sem ρ η v ∧ Ty.Mem ρ (v :: η) δ τ args I := by
  constructor
  · intro h; cases h with | ilam h₁ h₂ => exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩; exact .ilam h₁ h₂

@[simp] theorem ilam_nil {x q τ} : Ty.Mem ρ η δ (.ilam x q τ) [] I ↔ False := ⟨nofun, False.elim⟩

@[simp] theorem ilam_ty {x q τ c} : Ty.Mem ρ η δ (.ilam x q τ) (.ty c :: args) I ↔ False :=
  ⟨nofun, False.elim⟩

@[simp] theorem plam_iff {φ τ} : Ty.Mem ρ η δ (.plam φ τ) args I ↔ Ty.Mem ρ η δ τ args I := by
  constructor
  · intro h; cases h with | plam h => exact h
  · exact .plam

@[simp] theorem tlam_ty {X κ τ c} :
    Ty.Mem ρ η δ (.tlam X κ τ) (.ty c :: args) I ↔ Ty.Mem ρ η (c :: δ) τ args I := by
  constructor
  · intro h; cases h with | tlam h => exact h
  · exact .tlam

@[simp] theorem tlam_nil {X κ τ} : Ty.Mem ρ η δ (.tlam X κ τ) [] I ↔ False := ⟨nofun, False.elim⟩

@[simp] theorem tlam_idx {X κ τ v} : Ty.Mem ρ η δ (.tlam X κ τ) (.idx v :: args) I ↔ False :=
  ⟨nofun, False.elim⟩

@[simp] theorem tapp_iff {τ σ} :
    Ty.Mem ρ η δ (.tapp τ σ) args I ↔ Ty.Mem ρ η δ τ (.ty (.mk σ η δ) :: args) I := by
  constructor
  · intro h; cases h with | tapp h => exact h
  · exact .tapp

@[simp] theorem iapp_iff {τ e} :
    Ty.Mem ρ η δ (.iapp τ e) args I ↔ ∃ v, e.val ρ η = some v ∧ Ty.Mem ρ η δ τ (.idx v :: args) I := by
  constructor
  · intro h; cases h with | iapp h₁ h₂ => exact ⟨_, h₁, h₂⟩
  · rintro ⟨v, h₁, h₂⟩; exact .iapp h₁ h₂

@[simp] theorem tlet_iff {X τ σ} :
    Ty.Mem ρ η δ (.tlet X τ σ) args I ↔ Ty.Mem ρ η (.mk τ η δ :: δ) σ args I := by
  constructor
  · intro h; cases h with | tlet h => exact h
  · exact .tlet

end Ty.Mem

/-! ## Schemas -/

/-- `I` conforms to the schema `S` when the predicates of `S` are interpreted by `ρ`. -/
def Schema.Conforms (S : Schema) (ρ : Interp) (I : Instance) : Prop := Ty.Mem ρ [] [] S.body [] I

/-! ## Evaluation lemmas -/

@[simp] theorem Atom.val_var (ρ : Interp) (η : Env) (i : Nat) : (Atom.var i).val ρ η = η[i]? := rfl
@[simp] theorem Atom.val_glob (ρ : Interp) (η : Env) (i : Nat) :
    (Atom.glob i).val ρ η = some (.rel (ρ.get i)) := rfl
@[simp] theorem Atom.val_lit (ρ : Interp) (η : Env) (s : String) : (Atom.lit s).val ρ η = some (.str s) := rfl

@[simp] theorem Atom.strs_nil (ρ : Interp) (η : Env) : Atom.strs ρ η [] = some [] := rfl
@[simp] theorem Atom.strs_cons (ρ : Interp) (η : Env) (e : Atom) (es : List Atom) :
    Atom.strs ρ η (e :: es) =
      match e.val ρ η, Atom.strs ρ η es with
      | some (.str s), some ss => some (s :: ss)
      | _, _ => none := rfl

@[simp] theorem Formula.holds_true (ρ : Interp) (η : Env) : Formula.true.Holds ρ η := trivial
@[simp] theorem Formula.holds_app (ρ : Interp) (η : Env) (α : PredApp) :
    (Formula.app α).Holds ρ η ↔ α.Holds ρ η := Iff.rfl

@[simp] theorem PredApp.holds_mk (ρ : Interp) (η : Env) (h : Atom) (args : List Atom) :
    PredApp.Holds ρ η ⟨h, args⟩ ↔
      match h.val ρ η, Atom.strs ρ η args with
      | some (.rel R), some ts => R ts
      | _, _ => False := Iff.rfl

@[simp] theorem IdxSort.sem_str {ρ : Interp} {η : Env} {c : StrSort} {v : Val} :
    (IdxSort.str c).Sem ρ η v ↔ ∃ s, v = .str s ∧ c.Admits s := by
  cases v <;> simp [IdxSort.Sem]

@[simp] theorem IdxSort.sem_pred {ρ : Interp} {η : Env} {S : PredSig} {v : Val} :
    (IdxSort.pred S).Sem ρ η v ↔ ∃ R, v = .rel R ∧ (∀ ts,
      Forall₂ (fun s c => StrSort.Admits c s) ts S.sorts → R ts →
      ∀ r ∈ S.reqs, r.Holds ρ (ts.map .str ++ η)) ∧ S.Functional R := by
  cases v <;> simp [IdxSort.Sem, PredSig.Dom]

@[simp] theorem Env.sat_nil {ρ : Interp} {η : Env} : Env.Sat ρ η [] ↔ η = [] := by
  cases η <;> simp [Env.Sat]

@[simp] theorem Env.sat_var {ρ : Interp} {η : Env} {x : String} {q : IdxSort} {Ω : Ctx} :
    Env.Sat ρ η (.var x q :: Ω) ↔ ∃ v η', η = v :: η' ∧ Env.Sat ρ η' Ω ∧ q.Sem ρ η' v := by
  cases η with
  | nil => simp [Env.Sat]
  | cons v η =>
    simp only [Env.Sat, List.cons.injEq]
    exact ⟨fun h => ⟨v, η, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨h₁, h₂⟩, h⟩ => h₁ ▸ h₂ ▸ h⟩

@[simp high] theorem Env.sat_cons_var {v : Val} {ρ : Interp} {η : Env} {x : String} {q : IdxSort} {Ω : Ctx} :
    Env.Sat ρ (v :: η) (.var x q :: Ω) ↔ Env.Sat ρ η Ω ∧ q.Sem ρ η v := Iff.rfl

@[simp high] theorem IdxSort.sem_pred_rel {ρ : Interp} {η : Env} {S : PredSig} {R : List String → Prop} :
    (IdxSort.pred S).Sem ρ η (.rel R) ↔ (∀ ts,
      Forall₂ (fun s c => StrSort.Admits c s) ts S.sorts → R ts →
      ∀ r ∈ S.reqs, r.Holds ρ (ts.map .str ++ η)) ∧ S.Functional R := Iff.rfl

@[simp] theorem PredSig.respects_iff {ρ : Interp} {S : PredSig} {R : List String → Prop} :
    S.Respects ρ R ↔ (∀ ts, R ts → Forall₂ (fun s c => StrSort.Admits c s) ts S.sorts ∧
      ∀ r ∈ S.reqs, r.Holds ρ (ts.map .str)) ∧ S.Functional R := Iff.rfl

/-- A signature without functional dependencies constrains nothing. -/
@[simp] theorem PredSig.functional_nil {formals reqs} {R : List String → Prop} :
    PredSig.Functional { formals, reqs, fds := [] } R := nofun

@[simp] theorem Agree.nil {ts us : List String} : Agree [] ts us := nofun

@[simp] theorem Agree.cons {i : Nat} {is : List Nat} {ts us : List String} :
    Agree (i :: is) ts us ↔ ts[i]? = us[i]? ∧ Agree is ts us := by
  simp [Agree]

@[simp] theorem Env.sat_hyp {ρ : Interp} {η : Env} {φ : Formula} {Ω : Ctx} :
    Env.Sat ρ η (.hyp φ :: Ω) ↔ Env.Sat ρ η Ω ∧ φ.Holds ρ η := by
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

@[simp] theorem Interp.get_cons_zero {R : List String → Prop} {ρ : Interp} :
    Interp.get (R :: ρ) 0 = R := rfl
@[simp] theorem Interp.get_cons_succ {R : List String → Prop} {ρ : Interp} {i : Nat} :
    Interp.get (R :: ρ) (i + 1) = ρ.get i := rfl

theorem Forall₂.right_cons_iff {R : α → β → Prop} {l : List α} {b : β} {bs : List β} :
    Forall₂ R l (b :: bs) ↔ ∃ a as, l = a :: as ∧ R a b ∧ Forall₂ R as bs := by
  constructor
  · intro h; cases h with | cons h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
  · rintro ⟨a, as, rfl, h₁, h₂⟩; exact .cons h₁ h₂

theorem Forall₂.right_nil_iff {R : α → β → Prop} {l : List α} :
    Forall₂ R l [] ↔ l = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

/-- The signature of a declared predicate holds of its interpretation. -/
theorem Interp.Sat.get {ρ : Interp} {Δ : PCtx} (h : ρ.Sat Δ) {i : Nat} {P : String}
    {S : PredSig} (hi : Δ[i]? = some (P, S)) :
    ρ.length = Δ.length ∧ S.Respects ρ (ρ.get i) := by
  refine ⟨h.length_eq, ?_⟩
  suffices ∀ (l : Interp) (Δ : PCtx) (i : Nat), Forall₂ (fun R d => d.2.Respects ρ R) l Δ →
      Δ[i]? = some (P, S) → S.Respects ρ (l.get i) from this ρ Δ i h hi
  intro l Δ i h hi
  induction h generalizing i with
  | nil => simp at hi
  | cons h₁ _ ih =>
    cases i with
    | zero => simp at hi; subst hi; exact h₁
    | succ i => exact ih i (by simpa using hi)

/-- **Functional dependencies of declared predicates.** If the declared predicate `i` has the
dependency `fd`, two of its tuples that agree on `fd.lhs` agree on `fd.rhs`. -/
theorem Interp.Sat.funDep {ρ : Interp} {Δ : PCtx} (h : ρ.Sat Δ) {i : Nat} {P : String}
    {S : PredSig} (hi : Δ[i]? = some (P, S)) {fd : FunDep} (hfd : fd ∈ S.fds)
    {ts us : List String} (hts : ρ.get i ts) (hus : ρ.get i us) (hag : Agree fd.lhs ts us) :
    Agree fd.rhs ts us := by
  obtain ⟨-, htup, hfun⟩ := h.get hi
  exact hfun fd hfd ts us (htup ts hts).1 (htup us hus).1 hts hus hag

/-! ## Deriving functional dependencies

The kind checker and the normalizer accept a predicate where one with other functional dependencies
is expected if its own dependencies derive the expected ones (`FunDep.derives`). This is sound:
a relation that satisfies dependencies satisfies all that they derive. -/

section Derive

variable {D R : List String → Prop} {fds : List FunDep} {ts us : List String}

theorem Agree.append {A B : List Nat} : Agree (A ++ B) ts us ↔ Agree A ts us ∧ Agree B ts us := by
  simp only [Agree, List.mem_append, or_imp, forall_and]

/-- Two tuples of a relation that satisfies `fds` and agree on `A` agree after a pass of the
closure. -/
theorem FunDep.step_agree (hfds : ∀ fd ∈ fds, fd.Holds D R) (hts : D ts) (hus : D us)
    (hRt : R ts) (hRu : R us) {A : List Nat} (h : Agree A ts us) :
    Agree (FunDep.step fds A) ts us := by
  intro i hi
  rcases FunDep.mem_step.mp hi with hi | ⟨fd, hfd, hl, hr⟩
  · exact h i hi
  · exact hfds fd hfd ts us hts hus hRt hRu (fun j hj => h j (hl hj)) i hr

/-- Two tuples of a relation that satisfies `fds` and agree on `A` agree on the closure of `A`. -/
theorem FunDep.closure_agree (hfds : ∀ fd ∈ fds, fd.Holds D R) (hts : D ts) (hus : D us)
    (hRt : R ts) (hRu : R us) {A : List Nat} (h : Agree A ts us) :
    Agree (FunDep.closure fds A) ts us := by
  unfold FunDep.closure
  generalize fds.length + 1 = n
  induction n with
  | zero => exact h
  | succ n ih => exact FunDep.step_agree hfds hts hus hRt hRu ih

/-- **Soundness of `FunDep.derives`.** A relation that satisfies `fds` satisfies every dependency
they derive. -/
theorem FunDep.derives_sound {fd : FunDep} (hd : FunDep.derives fds fd = true)
    (hfds : ∀ f ∈ fds, f.Holds D R) : fd.Holds D R := by
  intro ts us hts hus hRt hRu hag j hj
  simp only [FunDep.derives, List.all_eq_true, List.contains_iff_mem] at hd
  exact FunDep.closure_agree hfds hts hus hRt hRu hag j (hd j hj)

/-- A dependency that holds on the domain `D` holds on any domain, if every tuple of the relation
lies in `D`. -/
theorem FunDep.Holds.of_dom {D' : List String → Prop} {fd : FunDep} (h : fd.Holds D R)
    (hD : ∀ ts, R ts → D ts) : fd.Holds D' R :=
  fun ts us _ _ hRt hRu => h ts us (hD ts hRt) (hD us hRu) hRt hRu

end Derive

/-- Add the tuple `ts` to the relation of the declared predicate `i`. Used to state how a command
changes the interpretation of a predicate. -/
def Interp.addTuple : Interp → Nat → List String → Interp
  | [], _, _ => []
  | R :: ρ, 0, ts => (fun us => R us ∨ us = ts) :: ρ
  | R :: ρ, i + 1, ts => R :: Interp.addTuple ρ i ts

/-- Remove the tuple `ts` from the relation of the declared predicate `i`. -/
def Interp.removeTuple : Interp → Nat → List String → Interp
  | [], _, _ => []
  | R :: ρ, 0, ts => (fun us => R us ∧ us ≠ ts) :: ρ
  | R :: ρ, i + 1, ts => R :: Interp.removeTuple ρ i ts

end SchemaTypes.Surface
