import SchemaTypes

/-!
# Comments on the names of a schema

`lake exe schemahtml` shows the comment of a name when the mouse is over it. These tests pin the rules
of `SchemaTypes.Html.Symbols`: which comment belongs to which definition, and which definition each
use of a name refers to.
-/

namespace Examples.Comments

open Lean Elab Command SchemaTypes.Surface.DSL SchemaTypes.Html

/-- The items of the schema with their comments, and the comments that belong to no item. -/
elab "#comments " stx:st_schema : command => do
  let map ← getFileMap
  let a := annotate map stx (startOf (← getRef))
  let full (s : SchemaTypes.Html.Symbol) := " › ".intercalate (a.path map s ++ [a.title map s])
  let items := a.symbols.toList.filter (·.isItem) |>.map fun s =>
    s!"{s.kind} {full s}: " ++ match s.doc with
      | some ls => " / ".intercalate ls
      | none => if a.shares s then "(as above)" else "(none)"
  let free := a.comments.toList.filter (·.item.isNone) |>.map fun c =>
    "no item: " ++ " / ".intercalate c.lines
  logInfo ("\n".intercalate (items ++ free))

/-- The uses of names in the schema, each with the definition that it refers to. -/
elab "#uses " stx:st_schema : command => do
  let map ← getFileMap
  let a := annotate map stx
  let full (s : SchemaTypes.Html.Symbol) := " › ".intercalate (a.path map s ++ [a.title map s])
  let uses := a.marks.toList.filter (fun m => m.defines.isNone && m.cls != "key") |>.map fun m =>
    let s := a.symbols[m.sym]!
    s!"{slice map m.start m.stop}: {s.kind} {full s}"
  let lost := a.unresolved.toList.map fun t => s!"unresolved: {slice map t.start t.stop}"
  logInfo ("\n".intercalate (uses ++ lost))

/-! ## Which comment belongs to which definition -/

/--
info: sort Code: a code / of two lines
sort Slot: after a blank line
field Slot › clinic: the clinic
field Slot › rest: (none)
field Slot › rest › day: a block / comment
field Slot › rest › time: (none)
optional field Slot › note: a note
predicate Appt: an appointment
field appts: the appointments
key family appts › [s : Slot]: (as above)
value of the node appts › [s : Slot] › @: the value
optional field appts › [s : Slot] › "no show": why the patient did not come
no item: about the next sorts
-/
#guard_msgs in
#comments
  -- a code
  -- of two lines
  sort Code = (str+ without '^')
  -- about the next sorts

  -- after a blank line
  sort Slot = tuple '^' {
    -- the clinic
    clinic : Code, rest : tuple ':' {
      /- a block
         comment -/
      day : Code, -- a comment beside a field belongs to no item
      time : str },
    -- a note
    note? : str }
  predicates
    -- an appointment
    Appt(s : Slot)
  end
  -- the appointments
  { appts : { [s : Slot] Appt(s) : {
    -- the value
    @ : str,
    -- why the patient did not come
    "no show"? : str } } }

/-! ## Which definition a name refers to -/

-- A sort, a predicate and a key may have the same name, a variable shadows a predicate, and the parts of
-- `v.at_.site` are linked one by one.
/--
info: Site: sort Site
Site: sort Site
s: parameter Site › s
t: parameter Site › t
Site: sort Site
Site: sort Site
Site: predicate Site
s: key sites › [s : Site] › s
Place: sort Place
Site: predicate Site
v: string visits › [k : str+] › v
at_: field Place › at_
site: field Place › at_ › site
v: string visits › [k : str+] › v
at_: field Place › at_
site: field Place › at_ › site
Site: sort Site
Site: predicate Site
s: variable of a case s
Site: sort Site
Seen: predicate Seen
Site: key seen › [Site : Site] › Site
Pair: type Pair
Site: sort Site
-/
#guard_msgs in
#uses
  sort Site = (str+ without '^', ':')
  sort Place = tuple '^' { at_ : tuple ':' { site : Site, room : str }, more : str }
  predicates
    Site(s : Site, t : str) where s -> t
    Seen(s : Site)
  end
  type Pair = (T :: *) => { a : str }
  in
  { sites : { [s : Site] Site(s, "x") : str },
    visits : { [k : str+] : { v : Place | Site(v.at_.site, "x"),
      case v.at_.site of | Site s => Site(s, "x") } },
    seen : { [Site : Site] Seen(Site) : str },
    pairs : (Pair !{ s : Site | true }) }

/--
info: P: predicate P
n: key ps › [n : pos] › n
Span: sort Span
P: predicate P
a: string x › a
range: field Span › range
first: field Span › range › first
-/
#guard_msgs in
#uses
  sort Span = tagged "E" { range : tuple ',' { first : pos, last : pos } }
  predicates P(n : pos) end
  { ps : { [n : pos] P(n) : "" }, x : { a : Span | P(a.range.first) } }

end Examples.Comments
