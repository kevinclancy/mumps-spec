import SchemaTypes.MUMPS.Spec

/-!
# Parsing functions and specifications

The inverse of `SchemaTypes.MUMPS.Print`: functions are read as MUMPS code, and specifications in
the MUMPS-like notation of `SchemaTypes.MUMPS.Spec`.

```
ADDCARD(c,k,a,t)
 IF $DATA(^customers(c)),'$DATA(^customers(c,"card",k)) SET ^customers(c,"card",k,"type")=t
 QUIT
```

```
SPEC ADDCARD(c:str+,k:str+,a,t:str+) FOR ECommerce
 CASE added
  REQUIRES CustId(c),'CardId(c,k),CardType(t)
  ADDS CardId(c,k)
  ENSURES ^customers(c,"card",k,"cardType")=t
```

Lean's own parser cannot read this notation, because its tokenizer reads `'` as the start of a
character literal. So these are hand-written parsers over a string. The commands `mumps_func` and
`mumps_spec` of `SchemaTypes.MUMPS.Elab` run them on a string literal in a Lean file.

## Functions

The first nonblank line is the label with its formal parameters. Every other nonblank line is
indented further, and holds commands separated by spaces. The commands are those of the fragment
(`SchemaTypes.MUMPS.Basic`): `SET`, `KILL`, `NEW` and `IF`, with the abbreviations `S`, `K`, `N` and
`I`, in upper or lower case. An `IF` takes the rest of its line as its body. A final `QUIT` (or `Q`), alone
on the last line, is optional. Sequences nest to the right.

## Specifications

The first nonblank line is `SPEC name(params) FOR Schema`, where a parameter may have a sort,
`x:str+`, `x:str`, `x:"s"`, or `x:Name` for a sort `Name` that the schema defines. Each later nonblank line starts with a keyword: `CASE name` begins a
case, and `REQUIRES`, `ADDS`, `REMOVES`, `PRESERVES` and `ENSURES` add comma-separated items to
the current case. A keyword may occur on several lines, and the items accumulate. Indentation is
not significant.

Errors carry the offset, in characters, at which they were detected.
-/

namespace SchemaTypes.MUMPS.Parse

open Spec Surface

/-- A parse error, at a character offset of the input. -/
structure Error where
  pos : Nat
  msg : String
  deriving Inhabited, Repr

/-- The input, and the end of the line being read. -/
structure Input where
  src : Array Char
  stop : Nat

/-- Parsers read the current line from a position. -/
abbrev P := ReaderT Input (StateT Nat (Except Error))

instance : Inhabited (P α) := ⟨fun _ i => .error ⟨i, ""⟩⟩

def fail (msg : String) : P α := do throw ⟨← get, msg⟩

def peek : P (Option Char) := do
  let i ← get
  let inp ← read
  pure (if i < inp.stop then inp.src[i]? else none)

def advance : P Unit := modify (· + 1)

partial def takeWhile (p : Char → Bool) : P String := do
  match ← peek with
  | some c => if p c then do advance; pure (c.toString ++ (← takeWhile p)) else pure ""
  | none => pure ""

def skipSpaces : P Unit := do let _ ← takeWhile (fun c => c == ' ' || c == '\t')

/-- Describe what the parser sees, for messages. -/
def found : P String := do
  match ← peek with
  | some c => pure s!"'{c}'"
  | none => pure "the end of the line"

def expect (c : Char) : P Unit := do
  if (← peek) == some c then advance else fail s!"expected '{c}', found {← found}"

/-- At least one space. -/
def space : P Unit := do
  if (← peek) == some ' ' || (← peek) == some '\t' then skipSpaces
  else fail s!"expected a space, found {← found}"

/-- Nothing but spaces until the end of the line. -/
def endOfLine : P Unit := do
  skipSpaces
  if (← peek).isSome then fail s!"unexpected {← found}"

def isNameStart (c : Char) : Bool := c.isAlpha || c == '%'

/-- A MUMPS name: a letter or `%`, then letters and digits. -/
def name (what : String) : P String := do
  match ← peek with
  | some c =>
    if isNameStart c then do advance; pure (c.toString ++ (← takeWhile Char.isAlphanum))
    else fail s!"expected {what}, found {← found}"
  | none => fail s!"expected {what}, found {← found}"

/-- A keyword: a run of letters, in upper case. -/
def keyword : P String := do pure (← takeWhile Char.isAlpha).toUpper

/-- `p`, then `p` after each comma. -/
partial def sepBy1 (p : P α) : P (List α) := do
  let x ← p
  if (← peek) == some ',' then do advance; pure (x :: (← sepBy1 p)) else pure [x]

/-- A string literal, in which `""` stands for `"`. -/
partial def strLit : P String := do
  expect '"'
  let rec go : P String := do
    match ← peek with
    | none => fail "unterminated string literal"
    | some '"' =>
      advance
      if (← peek) == some '"' then do advance; pure ("\"" ++ (← go)) else pure ""
    | some c => do advance; pure (c.toString ++ (← go))
  go

mutual
/-- A string literal, a variable, or a parenthesized expression. -/
partial def atom : P Expr := do
  match ← peek with
  | some '"' => pure (.lit (← strLit))
  | some '(' => do
    advance
    let e ← expr
    expect ')'
    pure e
  | some c =>
    if isNameStart c then pure (.var (← name "a variable"))
    else fail s!"expected a string literal or a variable, found {← found}"
  | none => fail s!"expected a string literal or a variable, found {← found}"

/-- Atoms joined by `_`, which associates to the left. -/
partial def expr : P Expr := do
  let rec more (e : Expr) : P Expr := do
    if (← peek) == some '_' then do advance; more (.cat e (← atom)) else pure e
  more (← atom)
end

/-- `(e₁,…,eₙ)`, possibly empty. -/
def args : P (List Expr) := do
  expect '('
  if (← peek) == some ')' then do advance; pure [] else
  let es ← sepBy1 expr
  expect ')'
  pure es

/-- `^g` or `^g(e₁,…,eₙ)`. -/
def gref : P GRef := do
  expect '^'
  let g ← name "the name of a global"
  if (← peek) == some '(' then pure ⟨g, ← args⟩ else pure ⟨g, []⟩

/-- `$DATA(^g(…))`, or its abbreviation `$D`. -/
def data : P GRef := do
  expect '$'
  let f ← keyword
  unless f == "DATA" || f == "D" do fail s!"${f} is not in the fragment; only $DATA is"
  expect '('
  let g ← gref
  expect ')'
  pure g

/-! ## Functions -/

partial def cond : P Cond := do
  match ← peek with
  | some '\'' => do advance; pure (.not (← cond))
  | some '$' => pure (.data (← data))
  | _ => fail s!"expected $DATA(…) or ', found {← found}"

/-- `x=e` or `^g(…)=e`. -/
def setArg : P Cmd := do
  if (← peek) == some '^' then
    let g ← gref
    expect '='
    pure (.set g (← expr))
  else
    let x ← name "a variable or a global"
    expect '='
    pure (.setLocal x (← expr))

def seqOf : Cmd → List Cmd → Cmd
  | c, [] => c
  | c, d :: ds => .seq c (seqOf d ds)

/-- The commands on the rest of a line, and whether they end with `QUIT`. -/
partial def cmds (allowQuit : Bool) : P (List Cmd × Bool) := do
  let start ← get
  let kw ← keyword
  let one (c : List Cmd) : P (List Cmd × Bool) := do
    skipSpaces
    if (← peek).isNone then pure (c, false) else
    let (rest, q) ← cmds allowQuit
    pure (c ++ rest, q)
  match kw with
  | "QUIT" | "Q" =>
    unless allowQuit do set start; fail "QUIT inside an IF is not in the fragment"
    skipSpaces
    if (← peek).isSome then fail "QUIT with an argument is not in the fragment"
    pure ([], true)
  | "SET" | "S" => do space; one (← sepBy1 setArg)
  | "KILL" | "K" => do
    space
    if (← peek) != some '^' then fail "only globals can be killed in the fragment"
    one ((← sepBy1 gref).map .kill)
  | "NEW" | "N" => do
    skipSpaces
    match ← peek with
    | none => fail "NEW without a variable is not in the fragment"
    | some '(' => fail "NEW with a list of excepted variables is not in the fragment"
    | some '^' => fail "NEW is for local variables, not for globals"
    | _ => one ((← sepBy1 (name "a variable")).map .newLocal)
  | "IF" | "I" => do
    space
    let cs ← sepBy1 cond
    space
    let (body, _) ← cmds false
    match body with
    | [] => fail "expected a command after the conditions of IF"
    | b :: bs => pure ([.ifThen cs (seqOf b bs)], false)
  | "" => fail s!"expected a command, found {← found}"
  | kw => do set start; fail s!"{kw} is not a command of the fragment (SET, KILL, NEW, IF, QUIT)"

/-- `NAME(p₁,…,pₙ)` -/
def label : P (String × List String) := do
  let f ← name "a label"
  if (← peek) != some '(' then do endOfLine; pure (f, []) else
  advance
  if (← peek) == some ')' then do advance; endOfLine; pure (f, []) else
  let ps ← sepBy1 (name "a parameter")
  expect ')'
  endOfLine
  pure (f, ps)

/-! ## Lines -/

/-- A line: where it starts, where its text starts (after the indentation), and where it ends. -/
structure Line where
  start : Nat
  text : Nat
  stop : Nat

def lines (src : Array Char) : List Line := Id.run do
  let mut out : Array Line := #[]
  let mut start := 0
  for i in [0:src.size + 1] do
    if i == src.size || src[i]! == '\n' then
      let stop := if i > start && src[i - 1]! == '\r' then i - 1 else i
      let mut text := start
      while text < stop && (src[text]! == ' ' || src[text]! == '\t') do text := text + 1
      if text < stop then out := out.push ⟨start, text, stop⟩
      start := i + 1
  out.toList

def Line.indent (l : Line) : Nat := l.text - l.start

/-- Run `p` on the text of the line. -/
def Line.run (src : Array Char) (l : Line) (p : P α) : Except Error α :=
  (p.run ⟨src, l.stop⟩).run' l.text

/-- Parse a function. -/
def func (s : String) : Except Error Func := do
  let src := s.toList.toArray
  match lines src with
  | [] => throw ⟨0, "expected a function"⟩
  | hdr :: rest =>
    let (f, ps) ← hdr.run src label
    let mut body : Array Cmd := #[]
    let mut quit : Option Nat := none
    for l in rest do
      if l.indent ≤ hdr.indent then
        throw ⟨l.text, "expected an indented line of commands; only the first line has a label"⟩
      if let some _ := quit then throw ⟨l.text, "QUIT must be the last command"⟩
      let (cs, q) ← l.run src (cmds true)
      body := body ++ cs
      if q then quit := some l.text
    match body.toList with
    | [] => throw ⟨hdr.stop, "expected at least one command besides QUIT"⟩
    | c :: cs => pure ⟨f, ps, seqOf c cs⟩

/-! ## Specifications -/

/-- The sort of a parameter in a specification's header: `str`, `str+`, `num`, `pos`, a string
literal, or the name of a sort that the schema defines, with its position. `num` and `pos` are read
only in lower case, because a schema may define a sort named `Num`. -/
inductive ParamSort where
  | sort (c : StrSort)
  | named (n : String) (pos : Nat)
  deriving Repr

def strSort : P ParamSort := do
  if (← peek) == some '"' then pure (.sort (.lit (← strLit))) else
  let start ← get
  let n ← takeWhile (fun c => c.isAlphanum || c == '_')
  if n.toUpper == "STR" then
    if (← peek) == some '+' then do advance; pure (.sort .strPlus) else pure (.sort .str)
  else if n == "num" then pure (.sort (.num false))
  else if n == "pos" then pure (.sort (.num true))
  else if !(n.toList.head?.any Char.isAlpha) then do
    set start
    fail s!"expected a sort (str, str+, num, pos, a string literal or the name of a sort), found {← found}"
  else pure (.named n start)

def param : P (String × Option ParamSort) := do
  let x ← name "a parameter"
  if (← peek) == some ':' then do advance; pure (x, some (← strSort)) else pure (x, none)

def term : P Term := do
  match ← peek with
  | some '"' => pure (.lit (← strLit))
  | some '^' => pure (.glob (← gref))
  | _ => pure (.arg (← name "a term"))

partial def specCond : P Spec.Cond := do
  match ← peek with
  | some '\'' => do advance; pure (.not (← specCond))
  | some '$' => pure (.data (← data))
  | some c =>
    -- `P(…)`, or a term that begins an equation
    let start ← get
    if isNameStart c then
      let x ← name "a predicate or a term"
      if (← peek) == some '(' then return .pred x (← args)
      set start
    let t₁ ← term
    match ← peek with
    | some '=' => do advance; pure (.eq t₁ (← term))
    | some '\'' => do advance; expect '='; pure (.not (.eq t₁ (← term)))
    | _ => fail s!"expected = or '= after the term, found {← found}"
  | none => fail s!"expected a condition, found {← found}"

/-- `P(e₁,…,eₙ)` -/
def predApp : P (String × List Expr) := do
  let p ← name "a predicate"
  pure (p, ← args)

/-- A parsed specification, with the function and schema that its header names. -/
structure SpecText where
  func : String
  params : List String
  schema : String
  /-- The specification. Its `sorts` omit the parameters whose sorts are named in `sortRefs`. -/
  spec : FuncSpec
  /-- The sorts of the parameters, in order, as written. -/
  paramSorts : List (String × ParamSort)
  /-- The offset of the header, and of each `CASE` line, by the name of the case. -/
  headerPos : Nat
  schemaPos : Nat
  casePos : List (String × Nat)
  deriving Repr

/-- `SPEC NAME(params) FOR Schema` -/
def header : P (String × List (String × Option ParamSort) × String × Nat) := do
  let kw ← keyword
  unless kw == "SPEC" do fail "a specification begins with SPEC"
  space
  let f ← name "the name of a function"
  let ps ← if (← peek) == some '(' then do
      advance
      if (← peek) == some ')' then do advance; pure []
      else
        let ps ← sepBy1 param
        expect ')'
        pure ps
    else pure []
  space
  let kw ← keyword
  unless kw == "FOR" do fail "expected FOR and the name of a schema"
  space
  let pos ← get
  let S ← takeWhile (fun c => c.isAlphanum || c == '.' || c == '_')
  if S.isEmpty then fail s!"expected the name of a schema, found {← found}"
  endOfLine
  pure (f, ps, S, pos)

/-- A clause of a case. -/
inductive Clause where
  | case (name : String)
  | requires (cs : List Spec.Cond)
  | effects (es : List Effect)
  | ensures (cs : List Spec.Cond)

def clause : P Clause := do
  let start ← get
  let kw ← keyword
  let r ← match kw with
    | "CASE" => do
      space
      let n ← takeWhile (fun c => c.isAlphanum || c == '_' || c == '%')
      if n.isEmpty then fail s!"expected the name of the case, found {← found}"
      pure (.case n)
    | "REQUIRES" => do space; pure (.requires (← sepBy1 specCond))
    | "ENSURES" => do space; pure (.ensures (← sepBy1 specCond))
    | "ADDS" => do space; pure (.effects ((← sepBy1 predApp).map fun (p, es) => .add p es))
    | "REMOVES" => do space; pure (.effects ((← sepBy1 predApp).map fun (p, es) => .remove p es))
    | "PRESERVES" => do space; pure (.effects ((← sepBy1 (name "a predicate")).map .preserves))
    | _ => do
      set start
      fail "expected CASE, REQUIRES, ADDS, REMOVES, PRESERVES or ENSURES"
  endOfLine
  pure r

/-- Parse a specification. -/
def spec (s : String) : Except Error SpecText := do
  let src := s.toList.toArray
  match lines src with
  | [] => throw ⟨0, "expected a specification"⟩
  | hdr :: rest =>
    let (f, ps, S, sPos) ← hdr.run src header
    let mut cases : Array Case := #[]
    let mut casePos : Array (String × Nat) := #[]
    for l in rest do
      match ← l.run src clause with
      | .case n =>
        cases := cases.push { name := n, requires := [] }
        casePos := casePos.push (n, l.text)
      | c =>
        let some cur := cases.back? | throw ⟨l.text, "expected CASE"⟩
        let cur := match c with
          | .requires cs => { cur with requires := cur.requires ++ cs }
          | .effects es => { cur with effects := cur.effects ++ es }
          | .ensures cs => { cur with ensures := cur.ensures ++ cs }
          | .case _ => cur
        cases := cases.pop.push cur
    pure { func := f, params := ps.map (·.1), schema := S,
           spec := { sorts := ps.filterMap (fun | (x, some (.sort c)) => some (x, c) | _ => none),
                     cases := cases.toList },
           paramSorts := ps.filterMap fun (x, c) => c.map (x, ·),
           headerPos := hdr.text, schemaPos := sPos, casePos := casePos.toList }

end SchemaTypes.MUMPS.Parse
