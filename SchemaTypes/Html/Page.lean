import SchemaTypes.Html.Symbols

/-!
# A web page for a schema

`page` displays the schemas of a file, with their layout as written. The names are links to their
definitions, and a window with the definition and its comment opens when the mouse is over a name.
The names in a window open further windows in the same way.
The page is one file: its style (`page.css`) and script (`page.js`) are copied into it.

A comment that a window shows is hidden in the text, unless the reader asks for the comments. Any
other comment stays visible, so that nothing is lost.
-/

namespace SchemaTypes.Html

open Lean

/-- A schema of a file. Positions are byte offsets in the file. -/
structure Source where
  name : String
  /-- The documentation comment of the schema. -/
  doc : Option String
  /-- The keyword `schema`. -/
  start : Nat
  /-- The end of `:=`. -/
  bodyStart : Nat
  names : Annotated

def escape (s : String) : String :=
  s.foldl (init := "") fun out c => out ++ match c with
    | '&' => "&amp;" | '<' => "&lt;" | '>' => "&gt;" | '"' => "&quot;" | c => c.toString

def tag (name cls body : String) : String :=
  s!"<{name} class=\"{cls}\">{body}</{name}>"

/-! ## Comments -/

/-- Text in which `` `…` `` is code. An unpaired quote stands for itself. -/
def inlineHtml (s : String) : String :=
  go (s.splitOn "`")
where
  go : List String → String
    | t :: c :: r@(_ :: _) => escape t ++ "<code>" ++ escape c ++ "</code>" ++ go r
    | [t, u] => escape t ++ "`" ++ escape u
    | [t] => escape t
    | [] => ""

/-- The lines of a comment as paragraphs. Lines that are indented by two spaces or more, such as a
list of flags, keep their layout, a row each. An empty line or a bullet begins a paragraph, and so does a line
such as `Types:` after the end of a sentence. -/
def commentHtml (lines : List String) : String :=
  let flush (out : String) (pre : Bool) : List String → String
    | [] => out
    | ls =>
      let ls := ls.reverse
      if pre then
        let rows := ls.map fun l => tag "span" "row" (inlineHtml (dropSpaces 2 l))
        out ++ "<pre>" ++ "".intercalate rows ++ "</pre>"
      else out ++ "<p>" ++ inlineHtml (" ".intercalate ls) ++ "</p>"
  let headsList (l : String) (before : List String) : Bool :=
    l.endsWith ":" && (before.head?.map (·.endsWith ".")).getD false
  let (out, pre, open_) := lines.foldl (init := ("", false, ([] : List String)))
    fun (out, pre, ls) l =>
      if l.isEmpty then (flush out pre ls, false, [])
      else if l.startsWith "  " then
        if pre then (out, true, l :: ls) else (flush out false ls, true, [l])
      else if pre || l.startsWith "* " || l.startsWith "- " || headsList l ls then
        (flush out pre ls, false, [l])
      else (out, false, l :: ls)
  flush out pre open_

/-! ## Names -/

/-- The style of a token that is not a name. -/
def tokenClass (s : String) : Option String :=
  match s.toList with
  | '"' :: _ | '\'' :: _ => some "str"
  | c :: _ => if c.isAlpha || s == "+" then some "kw" else none
  | [] => none

/-- Where a token is displayed. -/
inductive Place where
  /-- In the text of the schema, where definitions are the targets of links. -/
  | text
  /-- In the window of the symbol `self`. The name of that symbol has no window there, because it
  would be the same window again. -/
  | window (self : Nat)

/-- A token, with its parts linked. `pre` makes the names of this schema different from those of the
other schemas on the page. -/
def tokenHtml (a : Annotated) (map : FileMap) (pre : String) (place : Place) (t : Token) : String :=
  Id.run do
  let mut out := ""
  let mut pos := t.start
  for m in a.marks do
    if m.start < pos || m.stop > t.stop then continue
    let text := escape (slice map m.start m.stop)
    -- a bracket or a question mark belongs to the definition beside it
    let link := if m.cls == "key" || text == "?" then
        s!"<span class=\"{m.cls}\" data-s=\"{pre}{m.sym}\">{text}</span>"
      else s!"<a class=\"{m.cls}\" href=\"#{pre}{m.sym}\" data-s=\"{pre}{m.sym}\">{text}</a>"
    out := out ++ escape (slice map pos m.start) ++ match place, m.defines with
      | .text, some i =>
        s!"<span class=\"{m.cls}\" id=\"{pre}{i}\" data-s=\"{pre}{m.sym}\" tabindex=\"0\">{text}</span>"
      | .text, none => link
      | .window self, _ => if m.sym == self then tag "b" m.cls text else link
    pos := m.stop
  let rest := slice map pos t.stop
  if pos == t.start then
    match tokenClass rest with
    | some cls => return tag "span" cls (escape rest)
    | none => return escape rest
  return out ++ escape rest

/-! ## The window of a name -/

/-- The items around the symbol, outermost first. -/
partial def itemsAround (a : Annotated) (s : Symbol) : List Nat :=
  match s.owner with
  | some o => (a.symbols[o]?.map (itemsAround a)).getD [] ++ [o]
  | none => []

/-- The description of the `i`-th symbol `s`: what and where it is, its definition, and its comment. A
variable has no comment of its own, so it shows that of its sort and that of the item that binds it.
The only entry of a commented item shows the comment of that item. The names in the description have
windows too. -/
def symbolHtml (a : Annotated) (map : FileMap) (pre : String) (s : Symbol) (i : Nat) : String :=
  let name (j : Nat) : String :=
    let text := (a.symbols[j]?.map (a.title map)).getD ""
    s!"<a href=\"#{pre}{j}\" data-s=\"{pre}{j}\"><code>{escape text}</code></a>"
  let around := itemsAround a s
  let place := if around.isEmpty then "" else
    (if s.isItem then " in " else " of ") ++ " › ".intercalate (around.map name)
  let sig := String.join <| (a.summary map s).map fun
    | (_, some t) => tokenHtml a map pre (.window i) t
    | (text, none) => escape text
  let own := match s.doc with
    | some ls => tag "div" "text" (commentHtml ls)
    | none => ""
  let other (j : Option Nat) : String :=
    match j, j.bind (a.symbols[·]?) with
    | some j, some t => match t.doc with
      | some ls => tag "div" "text" (tag "div" "from" s!"{t.kind} {name j}" ++ commentHtml ls)
      | none => ""
    | _, _ => ""
  tag "div" "where" (s.kind ++ place) ++ tag "pre" "sig" sig ++ own ++
    (if s.isItem then (if a.shares s then other s.owner else "") else other s.sort ++ other s.owner)

/-! ## The text of a schema -/

/-- The whitespace and comments between two tokens. A header comment is hidden along with its
lines. -/
def gapHtml (a : Annotated) (map : FileMap) (start stop : Nat) : String := Id.run do
  let mut out := ""
  let mut pos := start
  let headers := a.comments.filter fun c => c.item.isSome && start ≤ c.start && c.stop ≤ stop
  for (b, e) in commentsIn map start stop do
    if b < pos then continue -- part of a header comment
    if let some h := headers.find? (·.start == b) then
      let first := (map.ofPosition ⟨lineOf map h.start, 0⟩).byteIdx
      let after := (map.ofPosition ⟨lineOf map h.stop + 1, 0⟩).byteIdx
      out := out ++ slice map pos first ++ tag "span" "doc" (escape (slice map first after))
      pos := after
    else
      out := out ++ slice map pos b ++ tag "span" "cm" (escape (slice map b e))
      pos := e
  return out ++ slice map pos stop

def schemaHtml (map : FileMap) (pre : String) (src : Source) : String := Id.run do
  let a := src.names
  let mut out := tag "span" "kw" "schema" ++
    escape (slice map (src.start + "schema".utf8ByteSize) src.bodyStart)
  let mut prev := src.bodyStart
  for t in a.tokens do
    out := out ++ gapHtml a map prev t.start ++ tokenHtml a map pre .text t
    prev := t.stop
  let windows := a.symbols.toList.zipIdx.map fun (s, i) =>
    s!"<template id=\"d{pre}{i}\">{symbolHtml a map pre s i}</template>\n"
  return s!"<pre class=\"schema\">{out}</pre>\n{String.join windows}"

-- Lake does not notice changes of these two files: after editing one, change this file as well.
def style : String := include_str "page.css"
def script : String := include_str "page.js"

/-- One schema of a page, the `i`-th. The heading is left out if it is the only one. -/
def sectionHtml (map : FileMap) (heading : Bool) (s : Source) (i : Nat) : String :=
  let title := if heading then s!"<h2 id=\"schema{i}\">{escape s.name}</h2>\n" else ""
  let about := match s.doc with
    | some d => tag "div" "about" (commentHtml (commentText ("/-" ++ d ++ "-/")))
    | none => ""
  title ++ about ++ schemaHtml map s!"s{i}-" s

/-- The page for the schemas `srcs` of the file `fileName`. -/
def page (fileName : String) (map : FileMap) (srcs : Array Source) : String :=
  let many := srcs.size > 1
  let title := if many then fileName else (srcs[0]?.map (·.name)).getD fileName
  let links := srcs.toList.zipIdx.map fun (s, i) => s!"<a href=\"#schema{i}\">{escape s.name}</a>"
  let nav := if many then "<nav>" ++ String.join links ++ "</nav>\n" else ""
  let body := String.join (srcs.toList.zipIdx.map fun (s, i) => sectionHtml map many s i)
  s!"<!DOCTYPE html>
<html lang=\"en\">
<head>
<meta charset=\"utf-8\">
<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">
<title>{escape title}</title>
<style>
{style}</style>
</head>
<body>
<main>
<h1>{escape title}</h1>
<div class=\"bar\"><span>{escape fileName}</span>
<span>Point at a name to read its comment. Click it to go to its definition.</span>
<label><input type=\"checkbox\" id=\"comments\"> Show comments in the text</label></div>
{nav}{body}</main>
<script>
{script}</script>
</body>
</html>
"

end SchemaTypes.Html
