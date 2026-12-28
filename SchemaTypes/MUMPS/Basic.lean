import SchemaTypes.Semantics.Types

/-!
# A fragment of MUMPS

The abstract syntax and semantics of a small fragment of MUMPS. Functions written in it are
specified and proven correct in `SchemaTypes.MUMPS.Spec`, and printed as MUMPS code by
`SchemaTypes.MUMPS.Print`.

## The fragment

* expressions: string literals, unsubscripted local variables, and concatenation `e₁_e₂`;
* global references `^g(e₁, …, eₙ)`;
* conditions: `$DATA(^g(…))`, true when a value is stored at the node or below it, and
  negation `'c`;
* commands: `SET` and `KILL` on globals, `SET` and `NEW` on locals, sequencing, and
  `IF c₁,…,cₙ body`.

An `IF` with several conditions evaluates them from left to right and stops at the first false
one, so a later condition is not evaluated (and cannot fail) when an earlier one is false.
`SET x=e₁,y=e₂` is `SET x=e₁ SET y=e₂`, a sequence, and so is `NEW x,y`.

## Local variables

A function sees the local variables of its caller, and a `SET` on one of them changes it for the
caller too. `NEW x` prevents this: it saves the value of `x` and makes `x` undefined, and the end of the
function, its `QUIT`, gives `x` the saved value back. A state therefore keeps the values that `NEW` has
saved, and `State.leave` restores them. In MUMPS an `IF` does not end the scope of a `NEW`, and neither
does it here: `NEW` in the body of an `IF` lasts until the end of the function.

## Errors

Evaluation fails, as in MUMPS, when it reads an undefined local variable (`<UNDEF>`) or uses the
empty string as a subscript of a global (`<NULSUBSC>`). A failing command stops the routine, and
the effects of the commands before it persist. `exec` returns the state either way, tagged with
whether the routine completed.

The semantics is a function. It is noncomputable only because `$DATA` asks whether some value is
stored below a node, which cannot be decided for an arbitrary instance. Loops are not in the
fragment yet.

## Not modeled

`$TEST` (no command in the fragment reads it), concurrent processes, and transactions. `NEW` without
arguments and `NEW (x)`, which save all variables or all but `x`, are not in the fragment.
-/

namespace SchemaTypes.MUMPS

open Surface

/-! ## Syntax -/

/-- Expressions. -/
inductive Expr where
  /-- A string literal `"s"`. -/
  | lit (s : String)
  /-- An unsubscripted local variable. -/
  | var (x : String)
  /-- The concatenation `e₁_e₂`. -/
  | cat (e₁ e₂ : Expr)
  deriving DecidableEq, Repr

/-- A global reference `^name(e₁, …, eₙ)`. -/
structure GRef where
  name : String
  subs : List Expr
  deriving DecidableEq, Repr

/-- Conditions of `IF`. -/
inductive Cond where
  /-- `$DATA(^g(…))`: a value is stored at the node or below it. -/
  | data (g : GRef)
  /-- `'c` -/
  | not (c : Cond)
  deriving DecidableEq, Repr

/-- Commands. -/
inductive Cmd where
  /-- `SET ^g(…)=e` -/
  | set (g : GRef) (e : Expr)
  /-- `KILL ^g(…)` -/
  | kill (g : GRef)
  /-- `SET x=e`, for a local variable `x` -/
  | setLocal (x : String) (e : Expr)
  /-- `NEW x`: save the value of the local variable `x` until the function ends, and make `x`
  undefined. -/
  | newLocal (x : String)
  /-- `c₁` then `c₂` -/
  | seq (c₁ c₂ : Cmd)
  /-- `IF c₁,…,cₙ body`: run `body` when every condition holds. -/
  | ifThen (conds : List Cond) (body : Cmd)
  deriving DecidableEq, Repr

/-! ## States -/

/-- Local variables. -/
abbrev Locals := String → Option String

/-- The locals `L`, with `v` as the value of `x`; `none` makes `x` undefined. -/
def Locals.update (L : Locals) (x : String) (v : Option String) : Locals :=
  fun y => if y = x then v else L y

@[simp] theorem Locals.update_apply (L : Locals) (x y : String) (v : Option String) :
    L.update x v y = if y = x then v else L y := rfl

/-- A state: the database, the local variables, and the values that `NEW` has saved in the current
function, the latest first. -/
structure State where
  glo : Instance
  loc : Locals
  saved : List (String × Option String) := []

/-- The result of running a command. Either way, the effects performed so far persist. -/
inductive Outcome where
  /-- The command completed. -/
  | ok (s : State)
  /-- The command stopped with an error. -/
  | error (s : State)

/-- The state at the end of a run, whether or not it completed. -/
def Outcome.state : Outcome → State
  | .ok s => s
  | .error s => s

/-! ## Semantics -/

/-- The value of an expression, or `none` if it reads an undefined variable. -/
def Expr.eval (L : Locals) : Expr → Option String
  | .lit s => some s
  | .var x => L x
  | .cat e₁ e₂ => do pure ((← e₁.eval L) ++ (← e₂.eval L))

/-- The values of the subscripts of a global reference, or `none` if one is undefined or empty.
-/
def evalSubs (L : Locals) : List Expr → Option (List String)
  | [] => some []
  | e :: es =>
    match e.eval L, evalSubs L es with
    | some s, some ss => if s = "" then none else some (s :: ss)
    | _, _ => none

/-- The path of a global reference: the name of the global, then its subscripts. -/
def GRef.path (L : Locals) (g : GRef) : Option (List String) :=
  (evalSubs L g.subs).map (g.name :: ·)

open Classical in
/-- The truth value of a condition, or `none` on an error. -/
noncomputable def Cond.eval (s : State) : Cond → Option Bool
  | .data g => (g.path s.loc).map fun p => decide (s.glo.Active p)
  | .not c => (c.eval s).map (!·)

/-- The conjunction of the conditions of an `IF`, evaluated from left to right, stopping at the
first false one. -/
noncomputable def evalConds (s : State) : List Cond → Option Bool
  | [] => some true
  | c :: cs =>
    match c.eval s with
    | some true => evalConds s cs
    | some false => some false
    | none => none

/-- Run a command. -/
noncomputable def exec : Cmd → State → Outcome
  | .set g e, s =>
    match g.path s.loc, e.eval s.loc with
    | some p, some v => .ok { s with glo := s.glo.set p v }
    | _, _ => .error s
  | .kill g, s =>
    match g.path s.loc with
    | some p => .ok { s with glo := s.glo.kill p }
    | none => .error s
  | .setLocal x e, s =>
    match e.eval s.loc with
    | some v => .ok { s with loc := s.loc.update x (some v) }
    | none => .error s
  | .newLocal x, s => .ok { s with loc := s.loc.update x none, saved := (x, s.loc x) :: s.saved }
  | .seq c₁ c₂, s =>
    match exec c₁ s with
    | .ok s' => exec c₂ s'
    | .error s' => .error s'
  | .ifThen conds body, s =>
    match evalConds s conds with
    | some true => exec body s
    | some false => .ok s
    | none => .error s

/-- Give the saved variables their values back, the latest `NEW` first. If a variable was saved more than
once, it ends with the value that it had before the first `NEW`. -/
def restore : List (String × Option String) → Locals → Locals
  | [], L => L
  | (x, v) :: r, L => restore r (L.update x v)

end SchemaTypes.MUMPS
