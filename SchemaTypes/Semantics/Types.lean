import SchemaTypes.Util
import SchemaTypes.Surface.Numbers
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

Proper types denote sets of instances. The clauses follow `doc/sections/mumps.tex`. A node type
constrains the value at the root of the instance (`Root.Sem`), and its keys: each is a label of a
field, or a key of a family, which satisfies the family's guards. A *total* family must also cover
every string that satisfies its guards: each has a value of the value type, which may be the empty
instance. A *subset* family covers only the keys present. There are no unions, so membership
involves no existential choice of predicates: every declared predicate is interpreted by `ρ`.

A schema denotes, for each interpretation `ρ` of its predicates, the set of instances that belong
to its body: `S.Conforms ρ I`. The predicates are parameters, interpreted from outside, and
`ρ.Sat S.preds` says that `ρ` respects their signatures: every tuple of a declared predicate has
the sorts of its formals and satisfies its requirements. A predicate *variable* is read more weakly
(`IdxSort.Sem`): its sorts are a domain, outside which it is unconstrained.

`Ty.Mem` is an inductive relation. The `simp` lemmas `Ty.Mem.var_iff`, `Ty.Mem.node_nil`, … unfold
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
  | num : isCanon pos l = true → StrSort.Matches (.num pos) l
  /-- The last field of a tuple. -/
  | field : StrSort.Matches c l → StrSort.Matches (.tuple x c []) l
  /-- A field of a tuple, its delimiter, and the rest of the tuple. -/
  | tuple : StrSort.Matches c l₁ → StrSort.Matches (.tuple y e r) l₂ → l = l₁ ++ δ :: l₂ →
      StrSort.Matches (.tuple x c ((δ, o, y, e) :: r)) l
  /-- A field of a tuple, if the next field is optional and absent. -/
  | stop : StrSort.Matches c l → StrSort.Matches (.tuple x c ((δ, true, y, e) :: r)) l
  | union : a ∈ alts → StrSort.Matches a l → StrSort.Matches (.union alts) l
  /-- A number, and what follows it. -/
  | numTuple : isCanon pos l₁ = true → StrSort.Matches c l₂ → l = l₁ ++ l₂ →
      StrSort.Matches (.numTuple x pos y c) l
  | without : StrSort.Matches c l → (∀ ch ∈ cs, ch ∉ l) → StrSort.Matches (.without c cs) l
  | only : StrSort.Matches c l → (∀ ch ∈ l, ch ∈ cs) → StrSort.Matches (.only c cs) l

/-- The strings of a string sort. -/
def StrSort.Admits (c : StrSort) (s : String) : Prop := c.Matches s.toList

@[simp] theorem StrSort.admits_str (s : String) : StrSort.str.Admits s := .str
@[simp] theorem StrSort.admits_strPlus (s : String) : StrSort.strPlus.Admits s ↔ s ≠ "" :=
  ⟨fun h => by cases h with | strPlus h => exact mt String.toList_eq_nil_iff.mpr h,
   fun h => .strPlus (mt String.toList_eq_nil_iff.mp h)⟩
@[simp] theorem StrSort.admits_lit (t s : String) : (StrSort.lit t).Admits s ↔ s = t :=
  ⟨fun h => by cases h with | lit h => exact String.toList_inj.mp h,
   fun h => .lit (h ▸ rfl)⟩

@[simp] theorem StrSort.admits_num (pos : Bool) (s : String) :
    (StrSort.num pos).Admits s ↔ isCanon pos s.toList = true :=
  ⟨fun h => by cases h with | num h => exact h, .num⟩

/-- What follows the first occurrences of the characters `ds` in `l`, in order. -/
def skipPast : List Char → List Char → List Char
  | [], l => l
  | δ :: ds, l => skipPast ds (l.dropWhile (· != δ)).tail

/-- `l` up to the first occurrence of `δ`, or all of it for `none`. -/
def upTo : Option Char → List Char → List Char
  | none, l => l
  | some δ, l => l.takeWhile (· != δ)

/-- The field of the string `s` that comes after the delimiters `before` and before the delimiter
`after`. If all the delimiters are `δ`, this is `$PIECE(s, δ, before.length + 1)` in MUMPS, except
that the last field (`after = none`) extends to the end of the string. -/
def projStr (before : List Char) (after : Option Char) (s : String) : String :=
  String.ofList (upTo after (skipPast before s.toList))

theorem skipPast_append : ∀ (ds ds' l : List Char),
    skipPast (ds ++ ds') l = skipPast ds' (skipPast ds l)
  | [], _, _ => rfl
  | _ :: ds, ds', _ => skipPast_append ds ds' _

/-- A field of the last field of a tuple is a field of the string: the delimiters are joined. -/
theorem projStr_projStr (ds ds' : List Char) (after : Option Char) (s : String) :
    projStr ds' after (projStr ds none s) = projStr (ds ++ ds') after s := by
  simp [projStr, upTo, skipPast_append]

/-- The number at the beginning of `s`, which MUMPS computes with a unary `+`. -/
def plusStr (s : String) : String := String.ofList (numHead s.toList)

/-- What follows the number at the beginning of `s`: `$EXTRACT(s,$LENGTH(+s)+1,$LENGTH(s))`. -/
def afterNumStr (s : String) : String := String.ofList (numRest s.toList)

/-- The characters of the field at a slot of the string `l`. -/
def Slot.read : Slot → List Char → List Char
  | .piece before after, l => upTo after (skipPast before l)
  | .num, l => numHead l
  | .rest, l => numRest l

/-- The field at a slot of the string `s`. -/
def Slot.str (f : Slot) (s : String) : String := String.ofList (f.read s.toList)

@[simp] theorem Slot.str_piece (before : List Char) (after : Option Char) (s : String) :
    (Slot.piece before after).str s = projStr before after s := rfl
@[simp] theorem Slot.str_num (s : String) : Slot.num.str s = plusStr s := rfl
@[simp] theorem Slot.str_rest (s : String) : Slot.rest.str s = afterNumStr s := rfl

/-- The value of an atom. -/
def Atom.val (ρ : Interp) (η : Env) : Atom → Option Val
  | .var i => η[i]?
  | .glob i => some (.rel (ρ.get i))
  | .lit s => some (.str s)
  | .proj e f =>
    match e.val ρ η with
    | some (.str s) => some (.str (f.str s))
    | _ => none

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

mutual
/-- `ρ; η ⊨ ψ`. In a `case`, the clauses of every branch whose sort admits the string must hold.
The rule `CL-Case` ensures that there is exactly one (`Clause.holds_case`). -/
def Clause.Holds (ρ : Interp) : Env → Clause → Prop
  | η, .holds φ => φ.Holds ρ η
  | η, .cases e bs =>
    match e.val ρ η with
    | some (.str s) => Clause.HoldBranches ρ η s bs
    | _ => False
/-- `ρ; η ⊨ ψ₁, …, ψₖ`. -/
def Clause.HoldAll (ρ : Interp) : Env → List Clause → Prop
  | _, [] => True
  | η, ψ :: ψs => ψ.Holds ρ η ∧ Clause.HoldAll ρ η ψs
/-- The clauses of the branches whose sorts admit `s` hold of `s`. -/
def Clause.HoldBranches (ρ : Interp) : Env → String → List (Branch Clause) → Prop
  | _, _, [] => True
  | η, s, ⟨_, c, ψs⟩ :: bs =>
    (c.Admits s → Clause.HoldAll ρ (.str s :: η) ψs) ∧ Clause.HoldBranches ρ η s bs
end

@[simp] theorem Clause.holdAll_iff {ρ : Interp} {η : Env} : ∀ {ψs : List Clause},
    Clause.HoldAll ρ η ψs ↔ ∀ ψ ∈ ψs, ψ.Holds ρ η
  | [] => by simp [Clause.HoldAll]
  | _ :: ψs => by simp [Clause.HoldAll, Clause.holdAll_iff (ψs := ψs)]

@[simp] theorem Clause.holdBranches_iff {ρ : Interp} {η : Env} {s : String} :
    ∀ {bs : List (Branch Clause)}, Clause.HoldBranches ρ η s bs ↔
      ∀ b ∈ bs, b.c.Admits s → ∀ ψ ∈ b.body, ψ.Holds ρ (.str s :: η)
  | [] => by simp [Clause.HoldBranches]
  | _ :: bs => by simp [Clause.HoldBranches, Clause.holdBranches_iff (bs := bs)]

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

/-- The root of a node type admits the value `v` at the root of an instance. With no root, there
is no value. With a root `@ : {x : c | φ}`, there is a string of `c` that satisfies `φ` (read by
`sat`), or, if the root is optional (`@?`), no value. -/
def Root.Sem {F : Type} (sat : String → F → Prop) : Option (Root F) → Option String → Prop
  | none, v => v = none
  | some r, none => r.required = false
  | some r, some s => r.c.Admits s ∧ sat s r.φ

@[simp] theorem Root.sem_none {F : Type} {sat : String → F → Prop} {v : Option String} :
    Root.Sem sat none v ↔ v = none := Iff.rfl
@[simp] theorem Root.sem_some_none {F : Type} {sat : String → F → Prop} {r : Root F} :
    Root.Sem sat (some r) none ↔ r.required = false := Iff.rfl
@[simp] theorem Root.sem_some_some {F : Type} {sat : String → F → Prop} {r : Root F} {s : String} :
    Root.Sem sat (some r) (some s) ↔ r.c.Admits s ∧ sat s r.φ := Iff.rfl

/-- `I ∈ ⟦τ⟧_{ρ,η,δ}(args)`. See the module documentation. -/
inductive Ty.Mem (ρ : Interp) : Env → List Closure → Ty → List Arg → Instance → Prop
  /-- A type variable denotes its definition. -/
  | var {η δ X τ η' δ' args I} :
      δ[X]? = some (.mk τ η' δ') → Ty.Mem ρ η' δ' τ args I → Ty.Mem ρ η δ (.var X) args I
  /-- A node type: the root admits the value at the root of the instance; every key is a label
  or belongs to a key family (a nonempty string, since MUMPS has no empty subscripts, of the
  family's key sort, that satisfies its guards); each field is a member of its type; and every
  string of a key family's sort that satisfies its guards and that the family must cover maps to a
  member of its value type. A total family covers every such string; a subset family, every key
  present. -/
  | node {η δ r fs Fs I} :
      Root.Sem (fun s ψs => ∀ ψ ∈ ψs, ψ.Holds ρ (.str s :: η)) r (I []) →
      (∀ t, (I.sub t).Nonempty → t ∈ fs.map Prod.fst ∨
        ∃ F ∈ Fs, t ≠ "" ∧ F.c.Admits t ∧ ∀ φ ∈ F.guards, φ.Holds ρ (.str t :: η)) →
      (∀ f ∈ fs, Ty.Mem ρ η δ f.2 [] (I.sub f.1)) →
      (∀ F ∈ Fs, ∀ t, F.c.Admits t → (∀ φ ∈ F.guards, φ.Holds ρ (.str t :: η)) →
        F.mode.Covers I t → Ty.Mem ρ (.str t :: η) δ F.body [] (I.sub t)) →
      Ty.Mem ρ η δ (.node r fs Fs) [] I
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

@[simp] theorem node_nil {r fs Fs} :
    Ty.Mem ρ η δ (.node r fs Fs) [] I ↔
      Root.Sem (fun s ψs => ∀ ψ ∈ ψs, ψ.Holds ρ (.str s :: η)) r (I []) ∧
      (∀ t, (I.sub t).Nonempty → t ∈ fs.map Prod.fst ∨
        ∃ F ∈ Fs, t ≠ "" ∧ F.c.Admits t ∧ ∀ φ ∈ F.guards, φ.Holds ρ (.str t :: η)) ∧
      (∀ f ∈ fs, Ty.Mem ρ η δ f.2 [] (I.sub f.1)) ∧
      (∀ F ∈ Fs, ∀ t, F.c.Admits t → (∀ φ ∈ F.guards, φ.Holds ρ (.str t :: η)) →
        F.mode.Covers I t → Ty.Mem ρ (.str t :: η) δ F.body [] (I.sub t)) := by
  constructor
  · intro h; cases h with | node h₁ h₂ h₃ h₄ => exact ⟨h₁, h₂, h₃, h₄⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩; exact .node h₁ h₂ h₃ h₄

@[simp] theorem node_cons {r fs Fs a} : Ty.Mem ρ η δ (.node r fs Fs) (a :: args) I ↔ False :=
  ⟨nofun, False.elim⟩

/-! The derived forms unfold to the clauses of the separate type formers they replace. -/

@[simp high] theorem dict_nil {x c m gs τ} :
    Ty.Mem ρ η δ (.dict x c m gs τ) [] I ↔
      I [] = none ∧
      (∀ t, (I.sub t).Nonempty → t ≠ "" ∧ c.Admits t ∧ ∀ φ ∈ gs, φ.Holds ρ (.str t :: η)) ∧
      (∀ t, c.Admits t → (∀ φ ∈ gs, φ.Holds ρ (.str t :: η)) → m.Covers I t →
        Ty.Mem ρ (.str t :: η) δ τ [] (I.sub t)) := by
  simp [node_nil]

@[simp high] theorem record_nil {fs} :
    Ty.Mem ρ η δ (.record fs) [] I ↔
      I [] = none ∧ (∀ t, (I.sub t).Nonempty → t ∈ fs.map Prod.fst) ∧
      ∀ f ∈ fs, Ty.Mem ρ η δ f.2 [] (I.sub f.1) := by
  simp [node_nil]

/-- An instance with a value at the root and no subtrees is a leaf. -/
theorem _root_.SchemaTypes.Surface.Instance.eq_leaf_iff {I : Instance} {s : String} :
    I = Instance.leaf s ↔ I [] = some s ∧ ∀ t, ¬ (I.sub t).Nonempty := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h₁, h₂⟩
    funext l
    cases l with
    | nil => simpa using h₁
    | cons t l =>
      have := Instance.not_nonempty_iff.mp (h₂ t)
      change I.sub t l = (Instance.leaf s).sub t l
      rw [this, Instance.leaf_sub]

@[simp high] theorem refine_nil {x c ψs} :
    Ty.Mem ρ η δ (.refine x c ψs) [] I ↔
      ∃ s, I = Instance.leaf s ∧ c.Admits s ∧ ∀ ψ ∈ ψs, ψ.Holds ρ (.str s :: η) := by
  have hk : (∀ t, (I.sub t).Nonempty → t ∈ ([] : List (String × Ty)).map Prod.fst ∨
      ∃ F ∈ ([] : List (Family Formula Ty)), t ≠ "" ∧ F.c.Admits t ∧
        ∀ φ ∈ F.guards, φ.Holds ρ (.str t :: η)) ↔ ∀ t, ¬ (I.sub t).Nonempty := by simp
  rw [node_nil, hk]
  simp only [Instance.eq_leaf_iff, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  constructor
  · rintro ⟨h₁, h₂⟩
    cases h : I [] with
    | none => simp [h] at h₁
    | some s => simp only [h, Root.sem_some_some] at h₁; exact ⟨s, ⟨rfl, h₂⟩, h₁⟩
  · rintro ⟨s, ⟨h₁, h₂⟩, h₃⟩; simp only [h₁, Root.sem_some_some]; exact ⟨h₃, h₂⟩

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
@[simp] theorem Atom.val_proj (ρ : Interp) (η : Env) (e : Atom) (f : Slot) :
    (Atom.proj e f).val ρ η =
      match e.val ρ η with
      | some (.str s) => some (.str (f.str s))
      | _ => none := rfl

@[simp] theorem Atom.strs_nil (ρ : Interp) (η : Env) : Atom.strs ρ η [] = some [] := rfl
@[simp] theorem Atom.strs_cons (ρ : Interp) (η : Env) (e : Atom) (es : List Atom) :
    Atom.strs ρ η (e :: es) =
      match e.val ρ η, Atom.strs ρ η es with
      | some (.str s), some ss => some (s :: ss)
      | _, _ => none := rfl

@[simp] theorem Clause.holds_holds (ρ : Interp) (η : Env) (φ : Formula) :
    (Clause.holds φ).Holds ρ η ↔ φ.Holds ρ η := by simp [Clause.Holds]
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
