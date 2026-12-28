import Examples.ECommerce
import Examples.Accept
import Examples.OrderIndex
import Examples.PackedKeys
import Examples.Nodes
import Examples.DataDictionary
import Examples.Fields
import Examples.Cases
import Examples.Flags

/-!
# Round trips through the pretty printer

`#test_roundtrip c` prints the schema `c` in the concrete syntax, parses and elaborates the printed
text, and checks that the result is the same term as `c`, up to name hints (the printer may rename
shadowed binders).
-/

namespace Examples.RoundTrip

open Lean Elab Command SchemaTypes.Surface SchemaTypes.Surface.DSL

def eraseSig (S : PredSig) : PredSig := { S with formals := S.formals.map fun (_, c) => ("", c) }

def eraseSort : IdxSort → IdxSort
  | .str c => .str c
  | .pred S => .pred (eraseSig S)

def eraseKind : Kind → Kind
  | .star => .star
  | .starPlus => .starPlus
  | .arrow κ ρ => .arrow (eraseKind κ) (eraseKind ρ)
  | .all _ q κ => .all "" (eraseSort q) (eraseKind κ)
  | .imp φ κ => .imp φ (eraseKind κ)

partial def eraseClause : Clause → Clause
  | .holds φ => .holds φ
  | .cases e bs => .cases e (bs.map fun ⟨_, c, ψs⟩ => ⟨"", c, ψs.map eraseClause⟩)

/-- Replace every name hint (but not field labels) by the empty string. -/
partial def eraseTy : Ty → Ty
  | .var X => .var X
  | .node r fs Fs =>
    .node (r.map fun ⟨_, c, ψs, req⟩ => ⟨"", c, ψs.map eraseClause, req⟩) (fs.map fun (l, τ) => (l, eraseTy τ))
      (Fs.map fun ⟨_, c, m, gs, τ⟩ => ⟨"", c, m, gs, eraseTy τ⟩)
  | .ilam _ q τ => .ilam "" (eraseSort q) (eraseTy τ)
  | .plam φ τ => .plam φ (eraseTy τ)
  | .tlam _ κ τ => .tlam "" (eraseKind κ) (eraseTy τ)
  | .tapp τ σ => .tapp (eraseTy τ) (eraseTy σ)
  | .iapp τ e => .iapp (eraseTy τ) e
  | .tlet _ τ σ => .tlet "" (eraseTy τ) (eraseTy σ)

def eraseSchema (S : Schema) : Schema :=
  ⟨S.preds.map fun (_, Sg) => ("", eraseSig Sg), eraseTy S.body⟩

elab "#test_roundtrip " c:ident : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverload c
  let S ← liftTermElabM <| unsafe evalConst Schema declName
  let printed := toString S
  match Parser.runParserCategory (← getEnv) `st_schema printed with
  | .error e => throwErrorAt c "the printed form does not parse: {e}\n{printed}"
  | .ok stx =>
    let S' ← liftCoreM <| elabSchema ⟨stx⟩
    unless toExpr (eraseSchema S) == toExpr (eraseSchema S') do
      throwErrorAt c "the printed form elaborates to a different term:\n{printed}"

#test_roundtrip Examples.ECommerce
#test_roundtrip Accept.captureAvoidance
#test_roundtrip Accept.higherKinded
#test_roundtrip Accept.indexAbstraction
#test_roundtrip Accept.literalArgument
#test_roundtrip Accept.multipleGuards
#test_roundtrip Accept.nullaryPredicate
#test_roundtrip Accept.predicateArgument
#test_roundtrip Accept.shadowedPredicate
#test_roundtrip Accept.typeApplication
#test_roundtrip Accept.noDecisionProcedure
#test_roundtrip Accept.unconstrainedKey
#test_roundtrip Accept.predicateSubsort
#test_roundtrip Accept.populatedSubkind
#test_roundtrip Accept.subsetGuards
#test_roundtrip Accept.nonemptyStrings
#test_roundtrip Accept.regions
#test_roundtrip Accept.permutedKeys
#test_roundtrip Accept.secondCandidate
#test_roundtrip Accept.relativeKeys
#test_roundtrip Accept.derivedDependency
#test_roundtrip OrderIndex.Orders
#test_roundtrip Accept.packedSorts
#test_roundtrip Nodes.Registry
#test_roundtrip Nodes.Notes
#test_roundtrip DataDictionary.FileManDD
#test_roundtrip Fields.Orders
#test_roundtrip Fields.Graph
#test_roundtrip Fields.Parties
#test_roundtrip Fields.Renamed
#test_roundtrip Cases.Dict
#test_roundtrip Cases.Nested
#test_roundtrip Flags.Links
#test_roundtrip Flags.Tags
#test_roundtrip Accept.sortedOperator
#test_roundtrip PackedKeys.Visits

/-- Functional dependencies in predicate sorts with anonymous binders, where a dependency is
followed directly by `->` or `=>`. -/
schema (unobservable) dependencyBeforeArrow :=
  predicates R(a : str, b : str) where a -> b end
  type Apply = (F :: pred (x : str, y : str) where x -> y -> *) => (F R)
  type Keyed = pred (x : str, y : str) where x -> y => { d : str }
  in { d : (Apply !Keyed) }

/--
info: predicates R(a : str, b : str) where a -> b end type Apply = (F :: pred (x : str, y : str) where x -> y -> *) => (F R) type Keyed = pred (x : str, y : str) where x -> y => { d : str } in { d : (Apply !Keyed) }
-/
#guard_msgs in
#eval IO.println (toString dependencyBeforeArrow)

#test_roundtrip dependencyBeforeArrow

/-- Optional fields at the end of a tuple. -/
schema optionalFields :=
  { a : { s : tuple '^' { x : (str without '^'), y? : (pos | ""), z? : str } | true },
    b : { s : tuple { x : (str without '^') : '^', y? : (str without ';') : ';', z? : str } | true } }

/--
info: { a : { s : tuple '^' { x : (str without '^'), y? : (pos | ""), z? : str } | true }, b : { s : tuple { x : (str without '^') : '^', y? : (str without ';') : ';', z? : str } | true } }
-/
#guard_msgs in
#eval IO.println (toString optionalFields)

#test_roundtrip optionalFields

/-- A dictionary whose key shadows the key of the enclosing dictionary. -/
schema (unobservable) shadowing :=
  predicates P(a : str) Q(a : str) end
  { d : { [x : str] P(x) : { [x : str] Q(x) : { r : { y : str | P(x) } } } } }

-- Shadowed binders are renamed when printed.
/--
info: predicates P(a : str) Q(a : str) end { d : { [x : str] P(x) : { [x' : str] Q(x') : { r : { y : str | P(x') } } } } }
-/
#guard_msgs in
#eval IO.println (toString shadowing)

#test_roundtrip shadowing

/-- Total and subset dictionaries with several keys, and nested dictionaries of different modes.
The keys of a chain share its mode, so a chain of subset dictionaries is printed with several keys
(`d`), but a subset dictionary around a total one is not (`b`). -/
schema (unobservable) modes :=
  predicates P(a : str) R(a : str, b : str) end
  { a : { [x, y] in R(x, y) : str },
    b : { [x : str] : { [y : str] P(y) : str } },
    c : { [x, y] R(x, y) : str },
    d : { [x : str] : { [y : str] in P(y) : str } } }

/--
info: predicates P(a : str) R(a : str, b : str) end { a : { [x : str, y : str] in R(x, y) : str }, b : { [x : str] : { [y : str] P(y) : str } }, c : { [x : str, y : str] R(x, y) : str }, d : { [x : str, y : str] in P(y) : str } }
-/
#guard_msgs in
#eval IO.println (toString modes)

#test_roundtrip modes

-- The outer dictionaries of a chain take the mode of the innermost one.
example : (match modes.body with
    | .record [(_, a), _, (_, c), _] =>
      (a matches .dict _ _ .subset [] (.dict _ _ .subset [_] _)) &&
      (c matches .dict _ _ .total [] (.dict _ _ .total [_] _))
    | _ => false) = true := rfl

-- A total dictionary without guards has no direct concrete syntax; it is printed with `true`.
/-- info: { [x : str] true : str } -/
#guard_msgs in
#eval IO.println (toString (Ty.dict "x" .str .total [] (.refine "_" .str [])))

end Examples.RoundTrip
