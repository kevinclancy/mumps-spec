import SchemaTypes

/-!
# `schemahtml`: display the schemas of a Lean file as a web page

    lake exe schemahtml Examples/DataDictionary.lean [-o FileManDD.html]

writes a page on which the comment of a sort, field, predicate or type appears when the mouse is
over its name (`SchemaTypes.Html.Page`). Without `-o`, the page is written to the current directory,
with the name of the Lean file.

The file is parsed by Lean itself, with the grammar of `SchemaTypes.Surface.DSL.Syntax`. Every schema
is checked as `lake build` would check it, and no page is written if one has an error. The other
declarations of the file, such as proofs, are skipped. Schemas inside `#guard_msgs` are skipped too,
because they are tests of error messages.
-/

open Lean Elab SchemaTypes.Html SchemaTypes.Surface.DSL

/-- Commands that a later schema may depend on. -/
def scopeCommands : List Name :=
  [``Parser.Command.namespace, ``Parser.Command.section, ``Parser.Command.end,
   ``Parser.Command.open, ``Parser.Command.set_option]

/-- The schema command `stx`, whose arguments are the documentation comment, `schema`,
`(unobservable)`, the name, `:=` and the schema. -/
def sourceOf (map : FileMap) (stx : Syntax) : Source :=
  let bodyStart := stopOf stx[4]
  { name := stx[3].getId.toString
    doc := stx[0].getOptional?.map fun d => (⟨d⟩ : TSyntax ``Parser.Command.docComment).getDocString
    start := startOf stx[1]
    bodyStart
    names := annotate map ⟨stx[5]⟩ bodyStart }

/-- Print the messages. The result says whether one of them is an error. -/
def report (msgs : MessageLog) : IO Bool := do
  for m in msgs.toList do
    if m.severity == .error then IO.eprint (← m.toString)
  return msgs.hasErrors

/-- The schemas of the file, or `none` if there is an error in one of them. -/
def readSchemas (path : System.FilePath) (input : String) : IO (Option (FileMap × Array Source)) := do
  let ictx := Parser.mkInputContext input path.toString
  let (header, pstate, msgs) ← Parser.parseHeader ictx
  let (env, msgs) ← processHeader header {} msgs ictx
  if ← report msgs then return none
  let mut st := Command.mkState env {} {}
  let mut ps := pstate
  let mut out := #[]
  repeat
    let scope := st.scopes.head!
    let pmctx := { env := st.env, options := scope.opts, currNamespace := scope.currNamespace,
                   openDecls := scope.openDecls }
    let (stx, ps', msgs) := Parser.parseCommand ictx pmctx ps {}
    ps := ps'
    if Parser.isTerminalCommand stx then break
    let isSchema := stx.isOfKind ``schemaCmd
    -- a skipped command may use notation, or open a namespace, of another skipped command
    if isSchema then
      -- the parser also reports what it skipped before the schema
      let line := lineOf ictx.fileMap (startOf stx)
      if ← report { unreported := (msgs.toList.filter (·.pos.line ≥ line)).toPArray' } then return none
    if isSchema || scopeCommands.contains stx.getKind then
      let ctx : Command.Context :=
        { fileName := ictx.fileName, fileMap := ictx.fileMap, snap? := none, cancelTk? := none }
      let ((), st') ← EIO.toIO (fun _ => IO.userError "the elaborator was interrupted")
        ((Command.elabCommandTopLevel stx ctx).run st)
      if isSchema then
        if ← report st'.messages then return none
      st := { st' with messages := {} }
    if isSchema then out := out.push (sourceOf ictx.fileMap stx)
  return some (ictx.fileMap, out)

def usage : String := "usage: lake exe schemahtml FILE.lean [-o PAGE.html]"

/-- The input and the output file. -/
def parseArgs : List String → Option (System.FilePath × System.FilePath)
  | [f] => some (f, ((System.FilePath.mk f).fileStem.getD "schema") ++ ".html")
  | [f, "-o", o] | ["-o", o, f] => some (f, o)
  | _ => none

unsafe def main (args : List String) : IO UInt32 := do
  let some (path, out) := parseArgs args | IO.eprintln usage; return 2
  if path.extension != some "lean" || path == out then IO.eprintln usage; return 2
  unless ← path.pathExists do
    IO.eprintln s!"there is no file {path}"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let some (map, srcs) ← readSchemas path (← IO.FS.readFile path) | return 1
  if srcs.isEmpty then
    IO.eprintln s!"{path} contains no schema; the command `schema` needs \
      `open SchemaTypes.Surface.DSL` before it"
    return 1
  IO.FS.writeFile out (page (path.fileName.getD "") map srcs)
  IO.println s!"wrote {out}"
  for s in srcs do
    let items := s.names.symbols.filter (·.isItem)
    let bare := s.names.bare
    IO.println s!"{s.name}: {items.size} definitions and fields, {bare.size} without a comment"
    for b in bare do
      let path := s.names.path map b ++ [s.names.title map b]
      IO.println s!"  line {lineOf map b.start}: {b.kind} {" › ".intercalate path}"
    for t in s.names.unresolved do
      IO.eprintln s!"  line {lineOf map t.start}: no definition was found for \
        '{slice map t.start t.stop}'"
  return 0
