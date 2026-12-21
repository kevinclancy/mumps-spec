import Examples.AddCard

/-!
# Writing functions and specifications in MUMPS notation

Tests of `mumps_func` and `mumps_spec`: round trips through the printer, and error messages.
-/

namespace Examples.MUMPSNotation

open SchemaTypes SchemaTypes.MUMPS Examples Examples.AddCard

/-! ## Round trips

Printing and parsing again gives back the same term. -/

def roundTripFunc (f : Func) : Bool :=
  match Print.func f with
  | .ok s => match Parse.func s with
    | .ok f' => f' == f
    | .error _ => false
  | .error _ => false

def roundTripSpec (f : Func) (schema : String) (spec : FuncSpec) : Bool :=
  match Parse.spec (Print.spec f schema spec) with
  | .ok t => t.func == f.name && t.params == f.params && t.schema == schema && t.spec == spec
  | .error _ => false

#guard roundTripFunc addCard
#guard roundTripSpec addCard "ECommerce" addCardSpec

/-- Every command of the fragment, abbreviations and lower case, `""` in a string, nested `IF`s,
and a `SET` with several arguments. -/
mumps_func everything := r#"
MOVE(x,y)
 s t=x,^log(x)="moved ""x""" i '$d(^a(y)) I $D(^a(x)) SET ^a(y)=t KILL ^a(x)
 K ^tmp
 q
"#

/--
info: MOVE(x,y)
 SET t=x
 SET ^log(x)="moved ""x"""
 IF '$DATA(^a(y)) IF $DATA(^a(x)) SET ^a(y)=t KILL ^a(x)
 KILL ^tmp
 QUIT
-/
#guard_msgs in
#eval match Print.func everything with | .ok s => IO.println s | .error e => IO.println e

#guard roundTripFunc everything

/-- Concatenation associates to the left; a concatenation on its right is parenthesized. -/
mumps_func pack := r#"
PACK(a,b)
 SET k=a_"^"_b,^x(k)=a_(b_"!"),^y(("<"_a)_">")=""
"#

/--
info: PACK(a,b)
 SET k=a_"^"_b
 SET ^x(k)=a_(b_"!")
 SET ^y("<"_a_">")=""
 QUIT
-/
#guard_msgs in
#eval match Print.func pack with | .ok s => IO.println s | .error e => IO.println e

#guard roundTripFunc pack

example : (Expr.cat (.cat (.var "a") (.lit "^")) (.var "b")).eval
    (fun x => if x = "a" then some "c1" else if x = "b" then some "d" else none) = some "c1^d" := by
  decide

/-- Sorts of every kind, every clause, `'=`, a literal argument, and a nullary predicate. -/
def everythingSpec : FuncSpec where
  sorts := [("x", .strPlus), ("y", .lit "gold")]
  cases := [
    { name := "first",
      requires := [.pred "P" [.var "x", .lit "k"], .not (.eq (.arg "y") (.lit "")),
        .eq (.glob ⟨"a", [.var "x"]⟩) (.arg "y"), .not (.data ⟨"tmp", []⟩)],
      effects := [.add "P" [.var "x", .lit "k"], .remove "Q" [], .preserves "R"],
      ensures := [.not (.pred "Q" [])] },
    { name := "second", requires := [] }]

/--
info: SPEC MOVE(x:str+,y:"gold") FOR S
 CASE first
  REQUIRES P(x,"k"),y'="",^a(x)=y,'$DATA(^tmp)
  ADDS P(x,"k")
  REMOVES Q()
  PRESERVES R
  ENSURES 'Q()
 CASE second
-/
#guard_msgs in
#eval IO.println (Print.spec everything "S" everythingSpec)

#guard roundTripSpec everything "S" everythingSpec

/-- Parameters whose arguments are canonical numbers. -/
def numberSpec : FuncSpec where
  sorts := [("a", .num false), ("b", .num true)]
  cases := [{ name := "only", requires := [.pred "P" [.var "a", .var "b"]] }]

/--
info: SPEC PACK(a:num,b:pos) FOR S
 CASE only
  REQUIRES P(a,b)
-/
#guard_msgs in
#eval IO.println (Print.spec pack "S" numberSpec)

#guard roundTripSpec pack "S" numberSpec

/-! ## Errors in functions -/

-- Errors are reported at their position in the text; the messages are pinned here.
/-- error: WRITE is not a command of the fragment (SET, KILL, IF, QUIT) -/
#guard_msgs in
mumps_func bad := r#"
F(x)
 SET ^a(x)="y" WRITE x
"#

/-- error: expected an indented line of commands; only the first line has a label -/
#guard_msgs in
mumps_func bad := r#"
F(x)
SET ^a(x)="y"
"#

/-- error: QUIT inside an IF is not in the fragment -/
#guard_msgs in
mumps_func bad := r#"
F(x)
 IF $DATA(^a(x)) QUIT
 SET ^a(x)="y"
"#

/-- error: QUIT must be the last command -/
#guard_msgs in
mumps_func bad := r#"
F(x)
 QUIT
 SET ^a(x)="y"
"#

/-- error: expected a string literal or a variable, found '1' -/
#guard_msgs in
mumps_func bad := r#"
F(x)
 SET ^a(x)=1
"#

/-- error: $ORDER is not in the fragment; only $DATA is -/
#guard_msgs in
mumps_func bad := r#"
F(x)
 IF $ORDER(^a(x)) SET ^a(x)="y"
"#

/-- error: unterminated string literal -/
#guard_msgs in
mumps_func bad := r#"
F(x)
 SET ^a(x)="y
"#

/-! ## Errors in specifications -/

/-- error: expected ')', found the end of the line -/
#guard_msgs in
mumps_spec bad for addCard := r#"
SPEC ADDCARD(c:str+,k:str+,a,t:str+) FOR ECommerce
 CASE present
  REQUIRES CardId(c,k
"#

/-- error: expected CASE -/
#guard_msgs in
mumps_spec bad for addCard := r#"
SPEC ADDCARD(c,k,a,t) FOR ECommerce
  REQUIRES CardId(c,k)
"#

/-- error: expected CASE, REQUIRES, ADDS, REMOVES, PRESERVES or ENSURES -/
#guard_msgs in
mumps_spec bad for addCard := r#"
SPEC ADDCARD(c,k,a,t) FOR ECommerce
 CASE present
  REQUIRE CardId(c,k)
"#

/-- error: expected = or '= after the term, found the end of the line -/
#guard_msgs in
mumps_spec bad for addCard := r#"
SPEC ADDCARD(c,k,a,t) FOR ECommerce
 CASE present
  REQUIRES c
"#

-- A sort is `str`, `str+`, `num`, `pos`, a literal, or a sort that the schema defines.
/-- error: the schema ECommerce defines no sort int -/
#guard_msgs in
mumps_spec bad for addCard := r#"
SPEC ADDCARD(c:int,k,a,t) FOR ECommerce
"#

/-- error: expected a sort (str, str+, num, pos, a string literal or the name of a sort), found '+' -/
#guard_msgs in
mumps_spec bad for addCard := r#"
SPEC ADDCARD(c:+,k,a,t) FOR ECommerce
"#

-- The header must agree with the function.
/-- error: the parameters of ADDCARD are (c,k,a,t), not (c,k,a) -/
#guard_msgs in
mumps_spec bad for addCard := r#"
SPEC ADDCARD(c,k,a) FOR ECommerce
"#

/-- error: addCard is the function ADDCARD, not ADDCARDS -/
#guard_msgs in
mumps_spec bad for addCard := r#"
SPEC ADDCARDS(c,k,a,t) FOR ECommerce
"#

/-- error: unknown schema Commerce -/
#guard_msgs in
mumps_spec bad for addCard := r#"
SPEC ADDCARD(c,k,a,t) FOR Commerce
"#

-- `Spec.check` runs on the parsed specification, and its errors point at the case.
/-- error: in case added: CardID is not a predicate of the schema -/
#guard_msgs in
mumps_spec bad for addCard := r#"
SPEC ADDCARD(c,k,a,t) FOR ECommerce
 CASE present
  REQUIRES CardId(c,k)
 CASE added
  REQUIRES CardID(c,k)
"#

/-- error: in case present: x is not a parameter of ADDCARD -/
#guard_msgs in
mumps_spec bad for addCard := r#"
SPEC ADDCARD(c,k,a,t) FOR ECommerce
 CASE present
  REQUIRES CardId(c,x)
"#

/-- error: a case cannot be named wellFormed -/
#guard_msgs in
mumps_spec bad for addCard := r#"
SPEC ADDCARD(c,k,a,t) FOR ECommerce
 CASE wellFormed
  REQUIRES CardId(c,k)
"#

end Examples.MUMPSNotation
