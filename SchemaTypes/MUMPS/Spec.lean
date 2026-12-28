import SchemaTypes.MUMPS.Basic

/-!
# Functions and their specifications

A *function* is a label with formal parameters, `ADDCARD(c,k,a,t)`, together with its body. It is
called with `DO ADDCARD(…)` or `$$ADDCARD(…)`.

A *specification* of a function, relative to a schema, gives sorts to some of the parameters,
as in `SPEC ADDCARD(c:str+,k:str+,a,t:str+)`, and is a list of *cases*. A parameter of sort `str+`
is a nonempty string, so it can be used as a subscript; a parameter without a sort is any string.
Each case has

* `REQUIRES`: conditions on the arguments, the database and the schema's predicates;
* `ADDS` / `REMOVES`: the tuples that the call adds to or removes from the predicates, and
  `PRESERVES`: predicates that the call does not change. A predicate that a case neither adds to
  nor removes from is preserved anyway; `PRESERVES` says so explicitly, and the checker rejects a
  case that also adds to or removes from it;
* `ENSURES`: conditions that hold after the call, on the new database and predicates.

A case means: whenever the arguments have the sorts of their parameters, the database conforms
to the schema, and the conditions of `REQUIRES` hold, the call completes without error, the database conforms to the schema with the predicates updated
as the case says, and the conditions of `ENSURES` hold. Cases need not be exclusive or exhaustive.
A call that matches no case has no guarantee.

The conditions mention only the arguments, never the caller's local variables. A MUMPS function
can still read a caller's variable (MUMPS scopes local variables dynamically), so the meaning of a
case quantifies over all the caller's local variables: the function must meet its specification
whatever they are. A case also says nothing about the caller's variables after the call. A function that
sets a variable without a `NEW` can meet its specification and still change a variable of its caller.

The vocabulary is meant to be familiar to MUMPS programmers: `$DATA(^g(…))`, `x=y` and `x'=y`
on strings, `'` for negation, and the schema's predicates applied to arguments, as in
`CardId(c,k)`. `SchemaTypes.MUMPS.Print` prints specifications in this form.
-/

namespace SchemaTypes.MUMPS

open Surface

/-- A function `name(p₁,…,pₙ)` with body `body`. -/
structure Func where
  name : String
  params : List String
  body : Cmd
  deriving DecidableEq, Repr

/-- Bind the formal parameters to the arguments, over the locals `L`. -/
def bindArgs : List String → List String → Locals → Locals
  | x :: xs, v :: vs, L => bindArgs xs vs (L.update x (some v))
  | _, _, L => L

/-- The state after the `QUIT` of a function with the parameters `ps`, called from the locals `L`. The
variables that the function saved with `NEW` have their values back, and so have the parameters, which
MUMPS saves by itself. Any other variable that the function has set stays set. -/
def State.leave (s : State) (ps : List String) (L : Locals) : State where
  glo := s.glo
  loc y := if y ∈ ps then L y else restore s.saved s.loc y

@[simp] theorem State.leave_glo (s : State) (ps : List String) (L : Locals) :
    (s.leave ps L).glo = s.glo := rfl

/-- Call `f` with the arguments `args`, on the database `glo`, from a caller whose local variables
are `L`. After an error the locals stay as they are, because the function has not reached its
`QUIT`. -/
noncomputable def Func.call (f : Func) (args : List String) (glo : Instance) (L : Locals) :
    Outcome :=
  match exec f.body { glo, loc := bindArgs f.params args L } with
  | .ok s => .ok (s.leave f.params L)
  | .error s => .error s

/-- The arguments as a valuation of the parameters, with no other variable defined. -/
def Func.argVals (f : Func) (args : List String) : Locals :=
  bindArgs f.params args fun _ => none

/-! ## Specifications -/

namespace Spec

/-- A term: a string literal, an argument, or the value stored at a global node. -/
inductive Term where
  | lit (s : String)
  | arg (x : String)
  /-- `^g(…)`: the value stored at the node, undefined if none is. -/
  | glob (g : GRef)
  deriving DecidableEq, Repr

/-- A condition. -/
inductive Cond where
  /-- `$DATA(^g(…))`: a value is stored at the node or below it. -/
  | data (g : GRef)
  /-- `P(e₁,…,eₙ)`: a predicate of the schema holds of the arguments. -/
  | pred (P : String) (args : List Expr)
  /-- `t₁=t₂`: both terms are defined and equal. -/
  | eq (t₁ t₂ : Term)
  /-- `'c` -/
  | not (c : Cond)
  deriving DecidableEq, Repr

/-- An effect on the predicates. -/
inductive Effect where
  /-- `ADDS P(e₁,…,eₙ)` -/
  | add (P : String) (args : List Expr)
  /-- `REMOVES P(e₁,…,eₙ)` -/
  | remove (P : String) (args : List Expr)
  /-- `PRESERVES P`: the predicate keeps its interpretation. This is the default for a predicate
  that no `ADDS` or `REMOVES` of the case mentions. -/
  | preserves (P : String)
  deriving DecidableEq, Repr

/-- A case of a specification. -/
structure Case where
  name : String
  requires : List Cond
  effects : List Effect := []
  ensures : List Cond := []
  deriving DecidableEq, Repr

end Spec

open Spec

/-- The index of the predicate `P` in a predicate context (the first predicate declared is `0`). -/
def predIdxIn : PCtx → String → Option Nat
  | [], _ => none
  | (Q, _) :: ps, P => if Q = P then some 0 else (predIdxIn ps P).map (· + 1)

/-- The index of the predicate `P` of `S`: `Atom.glob (S.predIdx P)` refers to it. -/
def _root_.SchemaTypes.Surface.Schema.predIdx (S : Schema) (P : String) : Option Nat :=
  predIdxIn S.preds P

/-- The arity of the predicate `P` of `S`. -/
def _root_.SchemaTypes.Surface.Schema.predArity (S : Schema) (P : String) : Option Nat :=
  (S.preds.find? (·.1 = P)).map (·.2.arity)

/-- The values of a list of expressions, or `none` if one is undefined. -/
def Expr.evalList (A : Locals) : List Expr → Option (List String)
  | [] => some []
  | e :: es =>
    match e.eval A, Expr.evalList A es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

namespace Spec

/-- The value of a term, given the arguments `A` and the database `glo`. -/
def Term.val (A : Locals) (glo : Instance) : Term → Option String
  | .lit s => some s
  | .arg x => A x
  | .glob g => (g.path A).bind glo

/-- The truth of a condition, given the arguments `A`, the interpretation `ρ` of the predicates of
`S`, and the database `glo`. -/
def Cond.Holds (S : Schema) (A : Locals) (ρ : Interp) (glo : Instance) : Cond → Prop
  | .data g => ∃ p, g.path A = some p ∧ glo.Active p
  | .pred P es => ∃ i vs, S.predIdx P = some i ∧ Expr.evalList A es = some vs ∧ ρ.get i vs
  | .eq t₁ t₂ => ∃ v, t₁.val A glo = some v ∧ t₂.val A glo = some v
  | .not c => ¬ c.Holds S A ρ glo

/-- The interpretation of the predicates after an effect. -/
def Effect.apply (S : Schema) (A : Locals) (ρ : Interp) : Effect → Interp
  | .add P es =>
    match S.predIdx P, Expr.evalList A es with
    | some i, some vs => ρ.addTuple i vs
    | _, _ => ρ
  | .remove P es =>
    match S.predIdx P, Expr.evalList A es with
    | some i, some vs => ρ.removeTuple i vs
    | _, _ => ρ
  | .preserves _ => ρ

/-- The interpretation of the predicates after the effects of a case. -/
def Case.apply (c : Case) (S : Schema) (A : Locals) (ρ : Interp) : Interp :=
  c.effects.foldl (Effect.apply S A) ρ

/-- The arguments have the sorts that `sorts` gives their parameters. -/
def ArgsAdmitted (f : Func) (sorts : List (String × StrSort)) (args : List String) : Prop :=
  ∀ x c, (x, c) ∈ sorts → ∀ v, f.argVals args x = some v → c.Admits v

/-- The function `f`, with the parameter sorts `sorts`, meets the case `c` of a specification
relative to the schema `S`. -/
def Case.Holds (c : Case) (S : Schema) (f : Func) (sorts : List (String × StrSort) := []) : Prop :=
  ∀ (args : List String) (ρ : Interp) (glo : Instance) (L : Locals),
    args.length = f.params.length → ArgsAdmitted f sorts args → ρ.Sat S.preds →
    S.Conforms ρ glo → (∀ φ ∈ c.requires, φ.Holds S (f.argVals args) ρ glo) →
    let ρ' := c.apply S (f.argVals args) ρ
    ∃ s', f.call args glo L = .ok s' ∧ ρ'.Sat S.preds ∧ S.Conforms ρ' s'.glo ∧
      ∀ φ ∈ c.ensures, φ.Holds S (f.argVals args) ρ' s'.glo

end Spec

/-- A specification of a function: the sorts of some of its parameters (the others have sort
`str`), and its cases. -/
structure FuncSpec where
  sorts : List (String × StrSort) := []
  cases : List Spec.Case
  deriving DecidableEq, Repr

/-- The function `f` meets every case of the specification `spec` relative to the schema `S`. -/
def Func.Meets (f : Func) (S : Schema) (spec : FuncSpec) : Prop :=
  ∀ c ∈ spec.cases, c.Holds S f spec.sorts

/-! ## Well-formedness of specifications

A specification is checked before anything is proven about it: its variables must be parameters of
the function, and its predicates must be predicates of the schema, applied to the right number of
arguments. Otherwise a condition could be false for a trivial reason, and a case could hold
vacuously. -/

namespace Spec

private def checkExpr (f : Func) : Expr → Except String Unit
  | .lit _ => pure ()
  | .var x => unless f.params.contains x do
      throw s!"{x} is not a parameter of {f.name}"
  | .cat e₁ e₂ => do checkExpr f e₁; checkExpr f e₂

private def checkGRef (f : Func) (g : GRef) : Except String Unit := g.subs.forM (checkExpr f)

private def checkPredApp (S : Schema) (f : Func) (P : String) (es : List Expr) :
    Except String Unit := do
  match S.predArity P with
  | none => throw s!"{P} is not a predicate of the schema"
  | some n => unless n == es.length do
      throw s!"{P} takes {n} argument(s), but is applied to {es.length}"
  es.forM (checkExpr f)

private def checkTerm (f : Func) : Term → Except String Unit
  | .lit _ => pure ()
  | .arg x => checkExpr f (.var x)
  | .glob g => checkGRef f g

private def checkCond (S : Schema) (f : Func) : Cond → Except String Unit
  | .data g => checkGRef f g
  | .pred P es => checkPredApp S f P es
  | .eq t₁ t₂ => do checkTerm f t₁; checkTerm f t₂
  | .not c => checkCond S f c

private def checkEffect (S : Schema) (f : Func) : Effect → Except String Unit
  | .add P es | .remove P es => checkPredApp S f P es
  | .preserves P => if (S.predArity P).isSome then pure () else
      throw s!"{P} is not a predicate of the schema"

/-- The predicates that the effects change. -/
private def Effect.changes : Effect → List String
  | .add P _ | .remove P _ => [P]
  | .preserves _ => []

/-- `PRESERVES P` must not contradict an `ADDS` or `REMOVES` of the same case. -/
private def checkPreserves (c : Case) : Except String Unit := do
  let changed := c.effects.flatMap Effect.changes
  for e in c.effects do
    if let .preserves P := e then
      if changed.contains P then
        throw s!"the case both preserves {P} and adds to or removes from it"

/-- Check that a specification is well formed. -/
def check (S : Schema) (f : Func) (spec : FuncSpec) : Except String Unit := do
  for (x, _) in spec.sorts do
    unless f.params.contains x do throw s!"{x} is not a parameter of {f.name}"
  unless (spec.sorts.map (·.1)).Nodup do throw "a parameter is given more than one sort"
  unless (spec.cases.map (·.name)).Nodup do throw "the names of the cases are not distinct"
  for c in spec.cases do
    let ctx := fun (e : String) => s!"in case {c.name}: {e}"
    match (do c.requires.forM (checkCond S f); c.effects.forM (checkEffect S f);
              checkPreserves c; c.ensures.forM (checkCond S f) : Except String Unit) with
    | .error e => throw (ctx e)
    | .ok () => pure ()

end Spec

end SchemaTypes.MUMPS
