import SchemaTypes.Surface.FunDep
import SchemaTypes.Surface.Sorts

/-!
# Contexts

A predicate context `Δ` (`PCtx`) lists the declared predicates of a schema, in declaration order.
It is fixed for a whole schema, and no binder changes it.

A sort context `Ω` is a single list of entries, innermost first. An entry either binds an index
variable (`Entry.var`) or records a hypothesis (`Entry.hyp`). Only `var` entries occupy de Bruijn
slots. Each entry is in the scope of the entries after it in the list, and of `Δ`.

A kind context `Γ` is a list of type variables and their kinds, innermost first. The kinds in `Γ`
are in the scope of the current sort context, so `Γ` is shifted whenever an index variable is
bound.
-/

namespace SchemaTypes.Surface

/-- An entry of a sort context. -/
inductive Entry where
  /-- An index variable `x : q`. -/
  | var (x : String) (q : IdxSort)
  /-- A hypothesis: a proof of `φ` is available. -/
  | hyp (φ : Formula)
  deriving DecidableEq, Repr, Inhabited

/-- Sort contexts, innermost entry first. -/
abbrev Ctx := List Entry

/-- Kind contexts, innermost type variable first. -/
abbrev KCtx := List (String × Kind)

namespace Ctx

/-- The sort of the index variable `i`, valid in the whole context. -/
def lookup : Ctx → Nat → Option IdxSort
  | [], _ => none
  | .hyp _ :: Ω, i => lookup Ω i
  | .var _ q :: _, 0 => some q.shift
  | .var _ _ :: Ω, i + 1 => (lookup Ω i).map IdxSort.shift

/-- The hypotheses of a context, each valid in the whole context. -/
def hyps : Ctx → List Formula
  | [] => []
  | .hyp φ :: Ω => φ :: hyps Ω
  | .var _ _ :: Ω => (hyps Ω).map Formula.shift

/-- The name hints of the index variables of a context, innermost first. Used for printing. -/
def names : Ctx → List String
  | [] => []
  | .hyp _ :: Ω => names Ω
  | .var x _ :: Ω => x :: names Ω

/-- The name hints of the index variables with their sorts, if they are strings, innermost first.
Used for printing. A string sort mentions no variables, so it needs no shifting. -/
def vars : Ctx → List (String × Option StrSort)
  | [] => []
  | .hyp _ :: Ω => vars Ω
  | .var x (.str c) :: Ω => (x, some c) :: vars Ω
  | .var x (.pred _) :: Ω => (x, none) :: vars Ω

/-- Extend a context with the string formals of a predicate signature. The first formal becomes
variable `0`. -/
def bindStrs (Ω : Ctx) (formals : List (String × StrSort)) : Ctx :=
  formals.map (fun (x, c) => Entry.var x (.str c)) ++ Ω

/-- Extend a context with a sequence of hypotheses, in order. -/
def assume (Ω : Ctx) (φs : List Formula) : Ctx :=
  φs.foldl (fun Ω φ => .hyp φ :: Ω) Ω

/-- `Ω ⊩ φ`: `Ω` contains a proof of `φ` (rules `E-True` and `E-Hyp`). Propositions are compared
syntactically. -/
def Entails (Ω : Ctx) (φ : Formula) : Prop := φ = .true ∨ φ ∈ Ω.hyps

instance (Ω : Ctx) (φ : Formula) : Decidable (Ω.Entails φ) :=
  inferInstanceAs (Decidable (_ ∨ _))

end Ctx

/-- The signature of the declared predicate `i`. -/
def PCtx.sig? (Δ : PCtx) (i : Nat) : Option PredSig := Δ[i]?.map Prod.snd

/-- The names of the declared predicates, in declaration order. Used for printing. -/
def PCtx.names (Δ : PCtx) : List String := Δ.map Prod.fst

/-- The sort of an atom (rules `A-Var`, `A-Glob`, `A-Lit` and `A-Proj`). The signature of a declared
predicate is closed, so it needs no shifting. A field has the sort that the tuple gives it. -/
def Atom.sortIn (Δ : PCtx) (Ω : Ctx) : Atom → Option IdxSort
  | .var i => Ω.lookup i
  | .glob i => (Δ.sig? i).map .pred
  | .lit s => some (.str (.lit s))
  | .proj e b a =>
    match e.sortIn Δ Ω with
    | some (.str c) => (c.proj b a).map .str
    | _ => none

/-- Shift a kind context past one new index binder. -/
def KCtx.shift (Γ : KCtx) : KCtx := Γ.map fun (X, κ) => (X, κ.shift)

/-- The kind of the type variable `X`. -/
def KCtx.lookup (Γ : KCtx) (X : Nat) : Option Kind := Γ[X]?.map Prod.snd

end SchemaTypes.Surface
