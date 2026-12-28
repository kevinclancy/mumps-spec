import SchemaTypes.Surface.DSL.Elab

/-!
# The names of a schema and their comments

`annotate` finds every definition in the concrete syntax of a schema, attaches to each definition
the comment written above it, and links every use of a name to its definition. `SchemaTypes.Html.Page`
turns the result into a web page that shows the comment when the mouse is over a name.

* An *item* is a definition that can have a comment of its own: a sort, a field of a tuple, a
  predicate, a type, or an entry of a node type (a root, a field or a key family).
* The *header comment* of an item is the block of comments on the lines directly above it, without a
  blank line in between. A comment above a node type with a single entry, such as
  `{ DD : … }`, belongs to that entry. Every other comment belongs to no item.
* Names are resolved as in `SchemaTypes.Surface.DSL.Elab`: variables shadow predicates, and `x.a.b`
  is a field of a field of `x`.

The input is a schema that the `schema` command accepts, so errors are not reported here. A name
that cannot be resolved is left without a link (`Annotated.unresolved`).
-/

namespace SchemaTypes.Html

open Lean SchemaTypes.Surface.DSL

/-- A definition: an item, or a variable. Positions are byte offsets in the source file. -/
structure Symbol where
  /-- What the symbol is, in words for the reader, such as `sort` or `key family`. -/
  kind : String
  name : String
  /-- An item, which can have a comment, as opposed to a variable. -/
  isItem : Bool
  /-- The item that this symbol is defined in. -/
  owner : Option Nat
  /-- For a variable, the named sort that it has. -/
  sort : Option Nat := none
  /-- The range of the whole definition. -/
  start : Nat
  stop : Nat
  /-- For the entry of a node type with a single entry, the position of its brace. -/
  brace : Option Nat := none
  /-- The header comment, line by line, without the comment marks. -/
  doc : Option (List String) := none
  deriving Inhabited

/-- A piece of the source text that stands for a symbol. -/
structure Mark where
  start : Nat
  stop : Nat
  /-- The symbol to describe when the mouse is over the text. -/
  sym : Nat
  /-- The symbol that is defined here, if this is a definition. -/
  defines : Option Nat := none
  /-- The style of the text: `sort`, `field`, `pred`, `type` or `var`. -/
  cls : String

/-- A token of the schema. -/
structure Token where
  start : Nat
  stop : Nat
  isIdent : Bool

/-- Consecutive comments, each on lines of its own. -/
structure CommentBlock where
  start : Nat
  stop : Nat
  lines : List String
  /-- The item whose header comment this is. -/
  item : Option Nat := none

structure Annotated where
  symbols : Array Symbol
  marks : Array Mark
  tokens : Array Token
  comments : Array CommentBlock

/-! ## Names -/

/-- What is known about a sort: its name if it has one, and its named fields. -/
inductive SortInfo where
  | mk (sym : Option Nat) (fields : List (String × Nat × SortInfo))
  deriving Inhabited

def SortInfo.sym : SortInfo → Option Nat | .mk s _ => s
def SortInfo.fields : SortInfo → List (String × Nat × SortInfo) | .mk _ fs => fs

/-- The names in scope, innermost first, each with its symbol. -/
structure Names where
  sorts : List (String × Nat × SortInfo) := []
  preds : List (String × Nat) := []
  vars : List (String × Nat × SortInfo) := []
  types : List (String × Nat) := []
  /-- The innermost item around the current position. -/
  item : Option Nat := none

structure WalkState where
  symbols : Array Symbol := #[]
  marks : Array Mark := #[]

abbrev WalkM := StateM WalkState

def startOf (stx : Syntax) : Nat := (stx.getPos?.map (·.byteIdx)).getD 0
def stopOf (stx : Syntax) : Nat := (stx.getTailPos?.map (·.byteIdx)).getD 0

def addSymbol (s : Symbol) : WalkM Nat := modifyGet fun st =>
  (st.symbols.size, { st with symbols := st.symbols.push s })

def addMark (m : Mark) : WalkM Unit := modify fun st => { st with marks := st.marks.push m }

/-- Link the text of `x` to the symbol `i`. -/
def use (x : Syntax) (i : Nat) (cls : String) : WalkM Unit :=
  addMark { start := startOf x, stop := stopOf x, sym := i, cls }

/-- The text of `x` is where the symbol `i` is defined. -/
def define (x : Syntax) (i : Nat) (cls : String) : WalkM Unit :=
  addMark { start := startOf x, stop := stopOf x, sym := i, defines := i, cls }

/-- A new item, whose definition is the whole of `stx`. -/
def newItem (ns : Names) (kind name : String) (stx : Syntax) : WalkM Nat :=
  addSymbol { kind, name, isItem := true, owner := ns.item, start := startOf stx, stop := stopOf stx }

/-- Bring the variable `x` into scope, whose binder is the text from `x` to the end of `last`. -/
def bindVar (ns : Names) (kind : String) (x : Ident) (last : Syntax) (c : SortInfo) :
    WalkM (Names × Nat) := do
  let i ← addSymbol { kind, name := identName x, isItem := false, owner := ns.item, sort := c.sym,
                      start := startOf x, stop := max (stopOf x) (stopOf last) }
  define x i "var"
  return ({ ns with vars := (identName x, i, c) :: ns.vars }, i)

/-- Link the parts of the dotted name `x.a.b`: the variable `x`, its field `a`, and the field `b` of
that. The result is what is known about the sort of the last part. -/
def usePath (ns : Names) (x : Ident) : WalkM SortInfo := do
  let whole := identName x
  if let some (i, c) := ns.vars.lookup whole then
    use x i "var"
    return c
  if let some i := ns.preds.lookup whole then
    use x i "pred"
    return default
  let parts := x.getId.eraseMacroScopes.components.map (·.toString (escape := false))
  match parts with
  | y :: rest =>
    let some (i, c) := ns.vars.lookup y | return default
    let mut pos := startOf x
    -- the parts are found by their lengths, unless a part is quoted: `«…»`
    let quoted := (stopOf x - startOf x) != (".".intercalate parts).utf8ByteSize
    unless quoted do
      addMark { start := pos, stop := pos + y.utf8ByteSize, sym := i, cls := "var" }
    pos := pos + y.utf8ByteSize + 1
    let mut c := c
    let mut last := i
    for ℓ in rest do
      let some (j, d) := c.fields.lookup ℓ | return default
      unless quoted do
        addMark { start := pos, stop := pos + ℓ.utf8ByteSize, sym := j, cls := "field" }
      pos := pos + ℓ.utf8ByteSize + 1
      c := d
      last := j
    if quoted then use x last "field"
    return c
  | [] => return default

/-! ## Walking over a schema -/

mutual
partial def walkSort (ns : Names) (stx : TSyntax `st_strsort) : WalkM SortInfo := do
  match stx with
  | `(st_strsort| $X:ident) =>
    let some (i, c) := ns.sorts.lookup (identName X) | return default
    use X i "sort"
    return .mk i c.fields
  | `(st_strsort| tuple $[$_d:char]? { $fs,* }) => walkFields ns fs.getElems.toList
  | `(st_strsort| tuple + { $fs,* }) => walkFields ns fs.getElems.toList
  | `(st_strsort| tagged $_:str { $fs,* }) => walkFields ns fs.getElems.toList
  | `(st_strsort| ( $c | $cs|* )) => walkUnion ns (c :: cs.getElems.toList)
  | `(st_strsort| ( | $cs|* )) => walkUnion ns cs.getElems.toList
  | `(st_strsort| ( $c $_:st_without )) => return .mk none (← walkSort ns c).fields
  | `(st_strsort| ( $c $_:st_from )) => return .mk none (← walkSort ns c).fields
  | _ => return default

partial def walkFields (ns : Names) (fs : List (TSyntax `st_tfield)) : WalkM SortInfo := do
  let fields ← fs.mapM fun (f : TSyntax `st_tfield) => do
    let x : Ident := ⟨f.raw[0]⟩
    let (name, optional) := tupleField x
    let i ← newItem ns (if optional then "optional field" else "field") (identName name) f
    define x i "field"
    return (identName name, i, ← walkSort { ns with item := i } ⟨f.raw[2]⟩)
  return .mk none fields

/-- A union has the fields that all of its alternatives have. They are described as in the first. -/
partial def walkUnion (ns : Names) (cs : List (TSyntax `st_strsort)) : WalkM SortInfo := do
  match ← cs.mapM (walkSort ns) with
  | [] => return default
  | c :: rest =>
    return .mk none <| c.fields.filter fun (x, _) => rest.all fun d => (d.fields.lookup x).isSome
end

def walkAtom (ns : Names) : TSyntax `st_atom → WalkM SortInfo
  | `(st_atom| $x:ident) => usePath ns x
  | _ => return default

def walkPredApp (ns : Names) : TSyntax `st_predapp → WalkM Unit
  | `(st_predapp| $P:ident ( $es,* )) => do
    discard <| usePath ns P
    es.getElems.forM fun e => discard <| walkAtom ns e
  | _ => return

def walkFormula (ns : Names) : TSyntax `st_formula → WalkM Unit
  | `(st_formula| $α:st_predapp) => walkPredApp ns α
  | _ => return

partial def walkClause (ns : Names) (stx : TSyntax `st_clause) : WalkM Unit := do
  match stx with
  | `(st_clause| $φ:st_formula) => walkFormula ns φ
  | `(st_clause| ( $ψ:st_clause )) => walkClause ns ψ
  | `(st_clause| case $e:st_atom $bs:st_branches) =>
    let c ← walkAtom ns e
    for b in bs.raw[1].getArgs do
      if b.isOfKind ``branchRest then
        b[3].getSepArgs.forM fun ψ => walkClause ns ⟨ψ⟩
      else
        let d ← walkSort ns ⟨b[1]⟩
        -- the variable of a branch is the string of the `case`, with the sort of the branch
        let d := if d.sym.isSome || !d.fields.isEmpty then d else c
        let mut ns' := ns
        if let some x := b[2].getOptional? then
          if x[0].isIdent then
            ns' := (← bindVar { ns with item := none } "variable of a case" ⟨x[0]⟩ x[0] d).1
            ns' := { ns' with item := ns.item }
        b[4].getSepArgs.forM fun ψ => walkClause ns' ⟨ψ⟩
  | _ => return

def walkSig (ns : Names) : TSyntax `st_sig → WalkM Unit
  | `(st_sig| ( $fs,* $[| $rs?,*]? ) $[where $fds?;*]?) => do
    let mut inner := ns
    let mut formals : List (String × Nat × SortInfo) := []
    for f in fs.getElems do
      let c ← walkSort ns ⟨f.raw[2]⟩
      let (ns', i) ← bindVar ns "parameter" ⟨f.raw[0]⟩ f c
      inner := { inner with vars := ns'.vars.take 1 ++ inner.vars }
      formals := (identName ⟨f.raw[0]⟩, i, c) :: formals
    if let some rs := rs? then
      let scope := inner
      rs.getElems.forM (walkPredApp scope)
    if let some fds := fds? then
      for fd in fds.getElems do
        for x in fd.raw[0].getSepArgs ++ fd.raw[2].getSepArgs do
          if let some (i, _) := formals.lookup (identName ⟨x⟩) then use x i "var"
  | _ => return

/-- The sort of a parameter of a type or a kind. -/
def walkIdxSort (ns : Names) : TSyntax `st_sort → WalkM SortInfo
  | `(st_sort| $c:st_strsort) => walkSort ns c
  | `(st_sort| prf $φ) => do walkFormula ns φ; return default
  | `(st_sort| pred $S) => do walkSig ns S; return default
  | _ => return default

partial def walkKind (ns : Names) (stx : TSyntax `st_kind) : WalkM Unit := do
  match stx with
  | `(st_kind| ( $κ )) => walkKind ns κ
  | `(st_kind| $κ:st_kind -> $ρ) => walkKind ns κ; walkKind ns ρ
  | `(st_kind| ( $x:ident : $q ) -> $κ) =>
    let c ← walkIdxSort ns q
    walkKind (← bindVar ns "parameter" x q c).1 κ
  | `(st_kind| $q:st_sort -> $κ) => discard <| walkIdxSort ns q; walkKind ns κ
  | _ => return

mutual
partial def walkTy (ns : Names) (stx : TSyntax `st_ty) : WalkM Unit := do
  match stx with
  | `(st_ty| { $es,* }) =>
    let es := es.getElems
    for e in es do
      let i ← walkEntry ns e
      if es.size == 1 then
        modify fun st => { st with
          symbols := st.symbols.modify i fun s => { s with brace := startOf stx } }
  | `(st_ty| { $x:ident : $c | $ψs,* }) =>
    let d ← walkSort ns c
    let (ns, _) ← bindVar ns "string" x c d
    ψs.getElems.forM (walkClause ns)
  | `(st_ty| ( $x:ident : $q ) => $τ) =>
    let c ← walkIdxSort ns q
    walkTy (← bindVar ns "parameter" x q c).1 τ
  | `(st_ty| ( $X:ident :: $κ ) => $τ) =>
    walkKind ns κ
    let i ← addSymbol { kind := "type parameter", name := identName X, isItem := false,
                        owner := ns.item, start := startOf X, stop := stopOf κ }
    define X i "type"
    walkTy { ns with types := (identName X, i) :: ns.types } τ
  | `(st_ty| $q:st_sort => $τ) => discard <| walkIdxSort ns q; walkTy ns τ
  | `(st_ty| $X:ident) => if let some i := ns.types.lookup (identName X) then use X i "type"
  | `(st_ty| $defs:st_typedef* in $τ) =>
    let mut ns := ns
    for d in defs do
      let X : Ident := ⟨d.raw[1]⟩
      let i ← newItem ns "type" (identName X) d
      define X i "type"
      walkTy { ns with item := i } ⟨d.raw[3]⟩
      ns := { ns with types := (identName X, i) :: ns.types }
    walkTy ns τ
  | `(st_ty| ( $τ $args* )) =>
    walkTy ns τ
    for arg in args do
      match arg with
      | `(st_arg| $e:st_atom) => discard <| walkAtom ns e
      | `(st_arg| ! $σ) => walkTy ns σ
      | _ => pure ()
  | _ => return

/-- An entry of a node type. The result is its symbol. -/
partial def walkEntry (ns : Names) (e : TSyntax `st_entry) : WalkM Nat := do
  match e with
  | `(st_entry| [ $keys,* ] in $gs,* : $τ) => walkFamily ns e keys.getElems gs.getElems τ
  | `(st_entry| [ $keys,* ] $gs,* : $τ) => walkFamily ns e keys.getElems gs.getElems τ
  | _ =>
    -- `@ : τ`, `ℓ : τ`, `"ℓ" : τ`, and with a question mark `@? : τ`, `ℓ? : τ`, `"ℓ"? : τ`
    let args := e.raw.getArgs
    let label := args[0]!
    let text := if label.isIdent then identName ⟨label⟩ else
      match label.isStrLit? with
      | some s => s.quote
      | none => "@"
    let optional := text.endsWith "?" || args.any (·.isToken "?")
    let text := if optional && text.endsWith "?" then (text.dropEnd 1).toString else text
    let kind := if text == "@" then "value of the node" else "field"
    let i ← newItem ns (if optional then "optional " ++ kind else kind) text e
    define label i "field"
    if let some q := args.find? (·.isToken "?") then use q i "field"
    walkTy { ns with item := i } ⟨args.back!⟩
    return i

partial def walkFamily (ns : Names) (e : Syntax) (keys : Array (TSyntax `st_key))
    (gs : Array (TSyntax `st_formula)) (τ : TSyntax `st_ty) : WalkM Nat := do
  let i ← newItem ns "key family" "" e
  -- the brackets stand for the family
  define e[0] i "key"
  use e[2] i "key"
  let mut inner := { ns with item := some i }
  for k in keys do
    let c ← match k with
      | `(st_key| $_:ident : $c) => walkSort ns c
      | _ => pure default
    inner := (← bindVar inner "key" ⟨k.raw[0]⟩ k c).1
  let scope := inner
  gs.forM (walkFormula scope)
  walkTy scope τ
  return i
end

/-- `sort X = c`, or `sort X = | c₁ | … | cₙ`. -/
def walkSortDef (ns : Names) (d : TSyntax `st_sortdef) : WalkM Names := do
  let X : Ident := ⟨d.raw[1]⟩
  let i ← newItem ns "sort" (identName X) d
  define X i "sort"
  let inner := { ns with item := some i }
  let c ← match d with
    | `(st_sortdef| sort $_:ident = $c:st_strsort) => walkSort inner c
    | `(st_sortdef| sort $_:ident = $[| $cs]*) => walkUnion inner cs.toList
    | _ => pure default
  return { ns with sorts := (identName X, i, c) :: ns.sorts }

def walkSchema : TSyntax `st_schema → WalkM Unit
  | `(st_schema| $sdefs:st_sortdef* $[$pb?:st_predblock]? $τ:st_ty) => do
    let mut ns : Names := {}
    for d in sdefs do ns ← walkSortDef ns d
    if let some pb := pb? then
      for d in pb.raw[1].getArgs do
        let P : Ident := ⟨d[0]⟩
        let i ← newItem ns "predicate" (identName P) d
        define P i "pred"
        walkSig { ns with item := i } ⟨d[1]⟩
        ns := { ns with preds := (identName P, i) :: ns.preds }
    walkTy ns τ
  | _ => return

/-! ## Comments -/

/-- The text of a source file between two positions. -/
def slice (map : FileMap) (start stop : Nat) : String :=
  String.Pos.Raw.extract map.source ⟨start⟩ ⟨stop⟩

def lineOf (map : FileMap) (pos : Nat) : Nat := (map.toPosition ⟨pos⟩).line

/-- The tokens of `stx`, in order. -/
partial def tokensOf (stx : Syntax) (acc : Array Token := #[]) : Array Token :=
  match stx with
  | .node _ _ args => args.foldl (fun acc a => tokensOf a acc) acc
  | .atom .. | .ident .. =>
    if startOf stx < stopOf stx then
      acc.push { start := startOf stx, stop := stopOf stx, isIdent := stx.isIdent }
    else acc
  | .missing => acc

/-- The end of the line, or of the block comment, whose text is `cs`, as a number of bytes. `depth`
is the number of open block comments, or `0` for a comment to the end of the line. -/
def commentLength : (depth : Nat) → List Char → Nat → Nat
  | 0, '\n' :: _, n => n
  | 0, c :: cs, n => commentLength 0 cs (n + c.utf8Size)
  | d + 1, '-' :: '/' :: cs, n => if d == 0 then n + 2 else commentLength d cs (n + 2)
  | d + 1, '/' :: '-' :: cs, n => commentLength (d + 2) cs (n + 2)
  | d + 1, c :: cs, n => commentLength (d + 1) cs (n + c.utf8Size)
  | _, [], n => n

/-- The comments between two tokens, as ranges. There is nothing else there but whitespace. -/
partial def commentsIn (map : FileMap) (start stop : Nat) : List (Nat × Nat) :=
  if start ≥ stop then [] else
    let cs := (slice map start stop).toList
    match cs with
    | '-' :: '-' :: _ => let n := commentLength 0 cs 0; (start, start + n) :: commentsIn map (start + n) stop
    | '/' :: '-' :: r =>
      let n := commentLength 1 r 2
      (start, start + n) :: commentsIn map (start + n) stop
    | c :: _ => commentsIn map (start + c.utf8Size) stop
    | [] => []

/-- Remove `n` spaces from the beginning of `s`, or as many as there are. -/
def dropSpaces (n : Nat) (s : String) : String :=
  String.ofList (go n s.toList)
where
  go : Nat → List Char → List Char
    | n + 1, ' ' :: cs => go n cs
    | _, cs => cs

/-- The lines of a comment without the comment marks and the indentation that they share. -/
def commentText (s : String) : List String :=
  if s.startsWith "--" then [(dropSpaces 1 (s.drop 2).toString).trimAsciiEnd.toString]
  else
    let s := ((s.dropPrefix "/-").dropSuffix "-/").toString
    let s := ((s.dropPrefix "-").toString)
    match (s.splitOn "\n").map (·.trimAsciiEnd.toString) with
    | [] => []
    | first :: rest =>
      let indent (l : String) := (l.toList.takeWhile (· == ' ')).length
      let n := ((rest.filter (!·.isEmpty)).map indent).min?.getD 0
      let lines := first.trimAscii.toString :: rest.map (dropSpaces n)
      ((lines.dropWhile (·.isEmpty)).reverse.dropWhile (·.isEmpty)).reverse

/-- The blocks of comments between the token that ends at `start` and the token at `stop`, each with
whether it is directly above the second token. Comments that share a line with a token are left
out. -/
def blocksIn (map : FileMap) (start stop : Nat) : List (CommentBlock × Bool) :=
  let own := (commentsIn map start stop).filter fun (a, b) =>
    lineOf map start < lineOf map a && lineOf map b < lineOf map stop
  let blocks := own.foldl (init := ([] : List CommentBlock)) fun acc (a, b) =>
    let text := commentText (slice map a b)
    match acc with
    | c :: cs =>
      if lineOf map a == lineOf map c.stop + 1 then
        { c with stop := b, lines := c.lines ++ text } :: cs
      else { start := a, stop := b, lines := text } :: c :: cs
    | [] => [{ start := a, stop := b, lines := text }]
  blocks.reverse.map fun c => (c, lineOf map c.stop + 1 == lineOf map stop)

/-- The names of the schema `stx` in the file `map`, with their comments. -/
def annotate (map : FileMap) (stx : TSyntax `st_schema) (start : Nat := startOf stx) : Annotated :=
  Id.run do
  let st := ((walkSchema stx).run {}).2
  let tokens := tokensOf stx
  let mut symbols := st.symbols
  let mut comments := #[]
  let mut prev := start
  for t in tokens do
    for (c, above) in blocksIn map prev t.start do
      let item := if above then
          symbols.findIdx? fun s => s.isItem && (s.start == t.start || s.brace == some t.start)
        else none
      if let some i := item then
        symbols := symbols.modify i fun s => { s with doc := some c.lines }
      comments := comments.push { c with item }
    prev := t.stop
  return { symbols, tokens, comments, marks := st.marks.qsort (·.start < ·.start) }

/-- The names that are not linked to a definition. -/
def Annotated.unresolved (a : Annotated) : Array Token :=
  a.tokens.filter fun t => t.isIdent && !a.marks.any fun m => t.start ≤ m.start && m.stop ≤ t.stop

/-- An item that shares the comment of the item around it: the only entry of a node type, without a
comment of its own, as in `"B" : { [l : Label, n : pos] … }`. -/
def Annotated.shares (a : Annotated) (s : Symbol) : Bool :=
  s.isItem && s.doc.isNone && s.brace.isSome &&
    ((s.owner.bind (a.symbols[·]?)).bind (·.doc)).isSome

/-- The items without a comment. -/
def Annotated.bare (a : Annotated) : Array Symbol :=
  a.symbols.filter fun s => s.isItem && s.doc.isNone && !a.shares s

/-! ## Descriptions -/

/-- A piece of a description: its text, and the token that it is, unless it stands for something left
out. -/
abbrev Piece := String × Option Token

def textOf (ps : List Piece) : String := String.join (ps.map (·.1))

/-- The text from `start` to `stop` on one line, without comments. What is inside more than `depth`
braces is replaced by `…`. -/
def Annotated.oneLine (a : Annotated) (map : FileMap) (start stop : Nat) (depth : Nat) :
    List Piece := Id.run do
  let mut out : Array Piece := #[]
  let mut prev := start
  let mut level := 0
  for t in a.tokens do
    if t.start < start || t.stop > stop then continue
    let text := slice map t.start t.stop
    let space := prev < t.start && !out.isEmpty
    prev := t.stop
    if text == "}" then level := level - 1
    if level ≤ depth then
      if space then out := out.push (" ", none)
      out := out.push (text, some t)
    if text == "{" then
      level := level + 1
      if level == depth + 1 then out := out.push (" …", none)
  return out.toList

/-- The longest description that is still easy to read in a small window. -/
def maxSummary : Nat := 240

/-- The definition of the symbol `s` on one line, with as much detail as fits. -/
def Annotated.summary (a : Annotated) (map : FileMap) (s : Symbol) : List Piece :=
  let texts := [100, 3, 2, 1, 0].map (a.oneLine map s.start s.stop)
  match texts.find? fun ps => (textOf ps).length ≤ maxSummary with
  | some t => t
  | none => cut maxSummary (texts.getLast?.getD [])
where
  /-- As many pieces as fit in `n` characters. -/
  cut (n : Nat) : List Piece → List Piece
    | [] => []
    | p :: ps => if p.1.length ≤ n then p :: cut (n - p.1.length) ps else [(" …", none)]

/-- What a reader calls the symbol: its name, or for a key family its keys. -/
def Annotated.title (a : Annotated) (map : FileMap) (s : Symbol) : String :=
  if s.name.isEmpty then
    match a.tokens.find? fun t => s.start ≤ t.start && slice map t.start t.stop == "]" with
    | some t => textOf (a.oneLine map s.start t.stop 100)
    | none => "[…]"
  else s.name

/-- The titles of the items around the symbol, outermost first. -/
partial def Annotated.path (a : Annotated) (map : FileMap) (s : Symbol) : List String :=
  match s.owner.bind (a.symbols[·]?) with
  | some o => a.path map o ++ [a.title map o]
  | none => []

end SchemaTypes.Html
