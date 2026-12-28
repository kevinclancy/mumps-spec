import SchemaTypes.MUMPS.Spec
import SchemaTypes.Surface.Pretty

/-!
# Printing functions and specifications

Functions print as MUMPS code, and specifications in a MUMPS-like notation meant to be read and
written by MUMPS programmers. `SchemaTypes.MUMPS.Parse` reads both back:
```
SPEC ADDCARD(c:str+,k:str+,a,t:str+) FOR ECommerce
 CASE added
  REQUIRES CustId(c),'CardId(c,k),CardType(t)
  ADDS CardId(c,k)
  ENSURES ^customers(c,"card",k,"cardType")=t
```

## Lines

MUMPS commands on one line after an `IF` run only when its conditions hold. A top-level sequence
prints one command per line. The body of an `IF` prints on the `IF`'s line, which is correct as long
as no command in it follows a nested `IF`: that command would wrongly fall under the nested `IF`
too. Such bodies are reported as an error; they need a `DO` block, which the fragment lacks.
-/

namespace SchemaTypes.MUMPS.Print

open Spec

/-- A MUMPS string literal: quotes are doubled. -/
def strLit (s : String) : String := "\"" ++ s.replace "\"" "\"\"" ++ "\""

/-- An expression. Concatenation associates to the left, as MUMPS evaluates it, so a concatenation
on the right of another is parenthesized. -/
def expr : Expr → String
  | .lit s => strLit s
  | .var x => x
  | .cat e₁ (.cat e₂ e₃) => s!"{expr e₁}_({expr (.cat e₂ e₃)})"
  | .cat e₁ e₂ => s!"{expr e₁}_{expr e₂}"

def gref (g : GRef) : String :=
  if g.subs.isEmpty then s!"^{g.name}"
  else s!"^{g.name}({",".intercalate (g.subs.map expr)})"

def cond : Cond → String
  | .data g => s!"$DATA({gref g})"
  | .not c => "'" ++ cond c

/-- Whether the last command of `c` is an `IF`, so that a command printed after it on the same line
would fall under it. -/
def endsWithIf : Cmd → Bool
  | .ifThen _ _ => true
  | .seq _ c₂ => endsWithIf c₂
  | _ => false

/-- A command printed on one line. -/
def inline : Cmd → Except String String
  | .set g e => pure s!"SET {gref g}={expr e}"
  | .kill g => pure s!"KILL {gref g}"
  | .setLocal x e => pure s!"SET {x}={expr e}"
  | .newLocal x => pure s!"NEW {x}"
  | .seq c₁ c₂ => do
    if endsWithIf c₁ then
      throw "a command follows a nested IF on the same line; this needs a DO block"
    pure s!"{← inline c₁} {← inline c₂}"
  | .ifThen cs body => do pure s!"IF {",".intercalate (cs.map cond)} {← inline body}"

/-- The commands of a top-level sequence, one per line. -/
def lines : Cmd → List Cmd
  | .seq c₁ c₂ => lines c₁ ++ lines c₂
  | c => [c]

/-- A function, as MUMPS code. -/
def func (f : Func) : Except String String := do
  let body ← (lines f.body).mapM inline
  let header := s!"{f.name}({",".intercalate f.params})"
  pure ("\n".intercalate (header :: (body ++ ["QUIT"]).map (" " ++ ·)))

def term : Term → String
  | .lit s => strLit s
  | .arg x => x
  | .glob g => gref g

def specCond : Spec.Cond → String
  | .data g => s!"$DATA({gref g})"
  | .pred P es => s!"{P}({",".intercalate (es.map expr)})"
  | .eq t₁ t₂ => s!"{term t₁}={term t₂}"
  | .not (.eq t₁ t₂) => s!"{term t₁}'={term t₂}"
  | .not c => "'" ++ specCond c

def effect : Effect → String
  | .add P es => s!"ADDS {P}({",".intercalate (es.map expr)})"
  | .remove P es => s!"REMOVES {P}({",".intercalate (es.map expr)})"
  | .preserves P => s!"PRESERVES {P}"

def case (c : Case) : List String :=
  [s!" CASE {c.name}"] ++
  (if c.requires.isEmpty then [] else [s!"  REQUIRES {",".intercalate (c.requires.map specCond)}"]) ++
  c.effects.map (s!"  {effect ·}") ++
  (if c.ensures.isEmpty then [] else [s!"  ENSURES {",".intercalate (c.ensures.map specCond)}"])

/-- A parameter, with its sort if it has one. A sort in `names` is printed as its name. -/
def param (names : List (String × Surface.StrSort)) (sorts : List (String × Surface.StrSort))
    (x : String) : String :=
  match sorts.lookup x with
  | some c => match names.find? (·.2 == c) with
    | some (n, _) => s!"{x}:{n}"
    | none => s!"{x}:{Surface.Pretty.ppStrSort c}"
  | none => x

/-- A specification of `f` relative to the schema named `schema`. The sorts in `names`, which
should be the schema's named sorts, are printed as their names. -/
def spec (f : Func) (schema : String) (s : FuncSpec) (names : List (String × Surface.StrSort) := []) :
    String :=
  "\n".intercalate
    (s!"SPEC {f.name}({",".intercalate (f.params.map (param names s.sorts))}) FOR {schema}" ::
      s.cases.flatMap case)

end SchemaTypes.MUMPS.Print
