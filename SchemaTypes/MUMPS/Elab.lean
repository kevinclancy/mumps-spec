import Lean
import SchemaTypes.MUMPS.Parse
import SchemaTypes.Surface.DSL.Elab

/-!
# Writing functions and specifications in MUMPS notation

After `open SchemaTypes.MUMPS`:

* `mumps_func N := "…"` parses a function in MUMPS notation (`SchemaTypes.MUMPS.Parse.func`) and
  defines `N : Func`.
* `mumps_spec N for F := "…"` parses a specification of the function `F : Func`
  (`SchemaTypes.MUMPS.Parse.spec`), resolves the schema named after `FOR` in its header and the
  sorts named in it (a sort `X` of the schema `S` is the constant `S.X`), checks
  that the header agrees with `F` and that the specification is well formed (`Spec.check`), and
  defines `N : FuncSpec`, one constant `N.c : Spec.Case` for each case `c`, and the theorem
  `N.wellFormed : (Spec.check S F N).isOk = true`, which the kernel checks by evaluation.

MUMPS string literals contain `"`, so the text is best written as a raw string literal,
`r#"…"#`, in which `"` needs no escape. Errors are then reported at their exact position in the
text. In an ordinary string literal they are exact only if the literal has no escape sequences.
-/

namespace SchemaTypes.MUMPS

deriving instance Lean.ToExpr for Expr
deriving instance Lean.ToExpr for GRef
deriving instance Lean.ToExpr for Cond
deriving instance Lean.ToExpr for Cmd
deriving instance Lean.ToExpr for Func
deriving instance Lean.ToExpr for Spec.Term
deriving instance Lean.ToExpr for Spec.Cond
deriving instance Lean.ToExpr for Spec.Effect
deriving instance Lean.ToExpr for Spec.Case

open Lean Lean.Elab Lean.Elab.Command Surface

/-- A reference to the character `i` of the string literal `lit`, whose value is `s`. It is exact
for a raw string literal, and for an ordinary one without escape sequences; otherwise it is the
whole literal. -/
def charRef (lit : TSyntax `str) (s : String) (i : Nat) : CommandElabM Syntax := do
  let some r := lit.raw.getRange? | return lit
  let bytes := (← getFileMap).source.toUTF8
  let a := r.start.byteIdx
  let b := r.stop.byteIdx
  let start? : Option Nat :=
    if bytes.get! a == 'r'.toUInt8 then
      let hashes := ((List.range (b - a)).takeWhile fun k => bytes.get! (a + 1 + k) == '#'.toUInt8)
      some (a + hashes.length + 2)
    else if (bytes.extract (a + 1) (b - 1)).data == s.toUTF8.data then some (a + 1)
    else none
  match start? with
  | none => return lit
  | some p =>
    let chars := s.toList
    let off := (String.ofList (chars.take i)).utf8ByteSize
    let w := ((chars.drop i).head?.map Char.utf8Size).getD 1
    return Syntax.ofRange ⟨⟨p + off⟩, ⟨p + off + w⟩⟩

/-- Add a definition with its documentation, declaration ranges and hover information. -/
def addDef (stx : Syntax) (doc? : Option (TSyntax ``Parser.Command.docComment)) (name : Ident)
    (declName : Name) (type value : Lean.Expr) : TermElabM Unit := do
  addAndCompile <| .defnDecl {
    name := declName, levelParams := [], type, value, hints := .regular 0, safety := .safe }
  enableRealizationsForConst declName
  if let some doc := doc? then
    addDocString declName (mkNullNode #[]) doc
  addDeclarationRangesFromSyntax declName stx name
  Term.addTermInfo' name (mkConst declName) (isBinder := true)

/-- `mumps_func N := "…"` -/
scoped syntax (name := mumpsFuncCmd) (docComment)? "mumps_func " ident " := " str : command

@[command_elab mumpsFuncCmd] def elabMumpsFunc : CommandElab := fun stx => do
  let `($[$doc?:docComment]? mumps_func $name:ident := $lit:str) := stx
    | throwUnsupportedSyntax
  let s := lit.getString
  let f ← match Parse.func s with
    | .ok f => pure f
    | .error e => throwErrorAt (← charRef lit s e.pos) e.msg
  let declName := (← getCurrNamespace) ++ name.getId
  liftTermElabM <| addDef stx doc? name declName (mkConst ``Func) (toExpr f)

unsafe def evalFuncUnsafe (n : Name) : CoreM Func := evalConstCheck Func ``Func n
@[implemented_by evalFuncUnsafe] opaque evalFunc (n : Name) : CoreM Func

unsafe def evalStrSortUnsafe (n : Name) : CoreM StrSort := evalConstCheck StrSort ``StrSort n
@[implemented_by evalStrSortUnsafe] opaque evalStrSort (n : Name) : CoreM StrSort

unsafe def evalSchemaUnsafe (n : Name) : CoreM Schema := evalConstCheck Schema ``Schema n
@[implemented_by evalSchemaUnsafe] opaque evalSchema (n : Name) : CoreM Schema

/-- `mumps_spec N for F := "…"` -/
scoped syntax (name := mumpsSpecCmd) (docComment)? "mumps_spec " ident " for " ident " := " str :
  command

@[command_elab mumpsSpecCmd] def elabMumpsSpec : CommandElab := fun stx => do
  let `($[$doc?:docComment]? mumps_spec $name:ident for $fn:ident := $lit:str) := stx
    | throwUnsupportedSyntax
  let s := lit.getString
  let t ← match Parse.spec s with
    | .ok t => pure t
    | .error e => throwErrorAt (← charRef lit s e.pos) e.msg
  -- The function, which the header must describe.
  let fName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo fn
  let f ← liftCoreM <| evalFunc fName
  let hdr ← charRef lit s t.headerPos
  unless t.func == f.name do
    throwErrorAt hdr s!"{fn.getId} is the function {f.name}, not {t.func}"
  unless t.params == f.params do
    throwErrorAt hdr s!"the parameters of {f.name} are ({",".intercalate f.params}), \
      not ({",".intercalate t.params})"
  -- The schema named after FOR.
  let sRef ← charRef lit s t.schemaPos
  let sName ← try liftCoreM <| realizeGlobalConstNoOverloadWithInfo (mkIdentFrom sRef t.schema.toName)
    catch _ => throwErrorAt sRef s!"unknown schema {t.schema}"
  let S ← liftCoreM <| evalSchema sName
  -- The sorts of the parameters. A named sort is the constant that the `schema` command defined.
  let mut sorts : Array (String × StrSort) := #[]
  let mut sortExprs : Array Lean.Expr := #[]
  for (x, c) in t.paramSorts do
    match c with
    | .sort c =>
      sorts := sorts.push (x, c)
      sortExprs := sortExprs.push (toExpr (x, c))
    | .named n pos =>
      let cName := sName ++ n.toName
      let ok ← match (← getEnv).find? cName with
        | some info => pure (info.type == mkConst ``StrSort)
        | none => pure false
      unless ok do
        throwErrorAt (← charRef lit s pos) s!"the schema {t.schema} defines no sort {n}"
      sorts := sorts.push (x, ← liftCoreM <| evalStrSort cName)
      sortExprs := sortExprs.push
        (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``String)
          (mkConst ``StrSort) (toExpr x) (mkConst cName))
  let t := { t with spec := { t.spec with sorts := sorts.toList } }
  -- Well-formedness, reported at the case it concerns.
  if let .error msg := Spec.check S f t.spec then
    let ref ← match t.casePos.find? (fun (c, _) => msg.startsWith s!"in case {c}:") with
      | some (_, p) => charRef lit s p
      | none => pure hdr
    throwErrorAt ref msg
  for (c, p) in t.casePos do
    if ["sorts", "cases", "wellFormed"].contains c then
      throwErrorAt (← charRef lit s p) s!"a case cannot be named {c}"
  let declName := (← getCurrNamespace) ++ name.getId
  liftTermElabM do
    -- def N.c : Spec.Case := …, for each case c
    let mut cases : Array Lean.Expr := #[]
    for c in t.spec.cases do
      let n := declName ++ Name.mkSimple c.name
      addAndCompile <| .defnDecl {
        name := n, levelParams := [], type := mkConst ``Spec.Case, value := toExpr c,
        hints := .regular 0, safety := .safe }
      enableRealizationsForConst n
      cases := cases.push (mkConst n)
    -- def N : FuncSpec := { sorts := …, cases := [N.c₁, …] }
    let casesList ← Meta.mkListLit (mkConst ``Spec.Case) cases.toList
    addDef stx doc? name declName (mkConst ``FuncSpec)
      (mkApp2 (mkConst ``FuncSpec.mk) (← Meta.mkListLit
        (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``String) (mkConst ``StrSort))
        sortExprs.toList) casesList)
    -- theorem N.wellFormed : (Spec.check S F N).isOk = true := Eq.refl true
    let type ← Term.elabType (← `((Spec.check $(mkCIdent sName) $(mkCIdent fName)
      $(mkCIdent declName)).isOk = true))
    let type ← instantiateMVars type
    addDecl <| .thmDecl {
      name := declName ++ `wellFormed, levelParams := [], type,
      value := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true) }

end SchemaTypes.MUMPS
