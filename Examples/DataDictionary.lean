import SchemaTypes

/-!
# The layout of FileMan's `^DD`

`FileManDD` describes the logical core of `^DD`, the global in which VA FileMan stores its data
dictionary, node for node. `doc/dd-translation.tex` explains the layout and the translation. The
schema needs node types, the sort `pos`, and formulas about the fields of tuples:

* `^DD(f)` has the fixed subscripts `0`, `"B"`, `"GL"`, `"IX"`, `"RQ"` and `"SB"` next to a child
  for each field number, such as `.01` or `2`. The family `[n : pos]` stands beside the labels
  because no label is a positive canonical number.
* `^DD(f,0)` holds the header of the file and has children too, so it has a root.
* The nodes of a field that need not be there are optional fields, such as `"DT"`.
* The first piece of `^DD(f,n,0)` is the label of the field, which is also a subscript of the index
  `^DD(f,"B")`. The refinement `{ h : FieldHdr | Label(f, n, h.label) }` says that they agree
  (`header_label_indexed`). In the same way, the files named by a cross-reference and by an entry
  of a variable pointer are files of the dictionary.

File numbers have the sort `num` instead of `pos`, because `^DD(0)` describes the data dictionary
itself.

* The fourth piece of `^DD(f,n,0)` says where the field is stored, as `node;position`, and the form of
  the position says what kind of field it is: `0` for a multiple, a positive number for a `^`-piece,
  `E1,30` for the characters 1 to 30, and a blank for a computed field, which is not stored. What
  follows depends on it too: a multiple has no fifth piece. The sort `Position` is the union of the
  four forms, and a `case` says for each of the first three that the location is the one in the index
  `^DD(f,"GL")` (`header_location_indexed`).

FileMan's `^DD` has more nodes than these; `doc/dd-translation.tex` lists them. A *file* is
FileMan's name for a table, a *field* for a column, and a *subfile* is a table nested in the records
of another. The word *header* means the string at a node `0`.

The schema does not say that a field whose type is `P200'` is listed in `^DD(200,0,"PT")`. A `case`
needs a code at the beginning, and FileMan writes the type among other flags in any order, as in
`RP200'` (`Examples/Cases.lean` has a simplified version that works).
-/

namespace Examples.DataDictionary

open SchemaTypes SchemaTypes.Surface SchemaTypes.Surface.DSL

schema FileManDD :=
  -- the name of a field, such as `SKILL`
  sort Label = (str+ without '^')
  -- a `^`-piece that the schema does not look into; it may be empty
  sort Piece = (str without '^')
  -- the subscript, in the records of a file, of the node that holds a field, such as `0` or `SX`
  sort Node = (str+ without '^', ';')
  -- the place of a field in its node: `0` for a multiple, `1` for a piece, `E1,30` for characters
  sort Loc = (str+ without '^')

  -- `^DD(f,0)`: the name of the file, its flags, its highest field number, its number of fields
  sort FileHdr = tuple '^' { name : Piece, flags : Piece, last : Piece, count : str }

  -- What follows `node;` in the header of a field: the position, and the input transform, if any.
  -- An input transform is M code that checks a value typed by a user, and kills `X` if it is bad.
  -- a multiple, a field with many entries, which are the records of a subfile: `SX;0`
  sort InMultiple = "0"
  -- a field in a `^`-piece of the node: `0;1^K:$L(X)>30 X`
  sort InPiece = tuple '^' { piece : pos, transform : str }
  -- a field in a range of characters of the node: `0;E1,30^K:$L(X)>30 X`
  sort InChars = tuple '^' { chars : tuple 'E' { t : "", range : Piece }, transform : str }
  -- a field that is not stored but computed by M code: ` ; ^S X=...`
  sort Computed = tuple '^' { blank : " ", code : str }
  sort Position = | InMultiple | InPiece | InChars | Computed
  -- `^DD(f,n,0)`: the name of the field; its data type and flags, such as `RF` (required, free text)
  -- or `P200'` (pointer to file 200); the global it points to, or its set of codes, such as
  -- `M:MALE;F:FEMALE`; and where it is stored, with its input transform
  sort FieldHdr = tuple '^' { label : Label, spec : Piece, ref : Piece,
                              rest : tuple ';' { node : Node, pos : Position } }

  -- `^DD(f,n,1,k,0)`: the file that a cross-reference belongs to, and its name (`3^B`), sometimes
  -- followed by its type and more
  sort XrefHdr = tuple '^' { file : num, rest : str }

  sort YN = | "y" | "n"
  -- `^DD(f,n,"V",k,0)`: a file that a variable pointer may point to, the message shown to the user,
  -- the order in which the files are searched, the prefix that selects this file, and whether
  -- the choice of entries is screened and whether new entries may be added (LAYGO)
  sort VEntry = tuple '^' { file : num, msg : Piece, order : Piece, pfx : Piece,
                            screen : YN, laygo : YN }
  -- when changes of a field are audited: yes, always; when edited or deleted; or no, never
  sort Audit = | "y" | "e" | "n"

  predicates
    -- `f` is the number of a file or a subfile
    File(f : num)
    -- the name of the file `f` is `nm`
    FileName(f : num, nm : str+ | File(f)) where f -> nm
    -- the file `f` has a field with the number `n`
    Field(f : num, n : pos | File(f))
    -- the name of the field `n` of `f` is `l`; no two fields of a file have the same name
    Label(f : num, n : pos, l : Label | File(f), Field(f, n)) where f, n -> l; f, l -> n
    -- the field `n` of `f` is stored at `loc` in the node `node` of each record; no two fields
    -- of a file share a location
    Stored(f : num, n : pos, node : Node, loc : Loc | File(f), Field(f, n))
      where f, n -> node, loc; f, node, loc -> n
    -- the field `n` of `f` must have a value in every record
    Required(f : num, n : pos | File(f), Field(f, n))
    -- the field `n` of `f` has cross-references
    Indexed(f : num, n : pos | File(f), Field(f, n))
    -- the field `n` of `f` is a multiple, whose entries are the records of the subfile `s`
    Sub(f : num, n : pos, s : num | File(f), Field(f, n), File(s)) where f, n -> s; s -> f, n
    -- the file `f` is pointed to by the field `m` of the file `g`
    PointedBy(f : num, g : num, m : pos | File(f), File(g), Field(g, m)) where g, m -> f
    -- the cross-reference `x` of the file `f` is set by the field `m` of `g`, where `g` is `f` or
    -- a subfile of it
    Xref(f : num, x : str+, g : num, m : pos | File(f), File(g), Field(g, m))
  end

  -- FileMan's layout of a list, also used inside `^DD`: an optional header at `0`, and entries
  -- numbered 1, 2, …
  type Multiple = (T :: *) => { "0"? : str, [k : pos] : T }
  -- lines of text (a word-processing field), each in the node `0` of its entry
  type Lines = (Multiple !{ "0" : str })

  -- `^DD(f,n)`: the definition of the field `n` of the file `f`
  type FieldDef = (f : num) => prf File(f) => (n : pos) => prf Field(f, n) => {
    -- the header: name, type, what it refers to, location and input transform
    "0" : { h : FieldHdr | Label(f, n, h.label),
      case h.rest.pos of
      | InMultiple m => Stored(f, n, h.rest.node, m)
      | InPiece p => Stored(f, n, h.rest.node, p.piece)
      | InChars c => Stored(f, n, h.rest.node, c.chars)
      | Computed => true },
    -- the cross-references of the field; for each one its header (`0`), and the M code that runs
    -- when a value is set (`1`) and when it is killed (`2`)
    "1"? : (Multiple !{ "0" : { x : XrefHdr | File(x.file) }, "1"? : str, "2"? : str }),
    -- the help prompt: a line of help shown to a user who enters the field
    "3"? : str,
    -- executable help: M code that runs when the user asks for help
    "4"? : str,
    -- who may read the field, delete its value, and write to it, as FileMan access codes
    "8"? : str,
    "8.5"? : str,
    "9"? : str,
    -- the description of the field, for its documentation
    "21"? : Lines,
    -- whether changes of the field are audited
    "AUDIT"? : { a : Audit | true },
    -- the date on which this definition was last edited, in FileMan's form, such as `3240131`
    "DT"? : num,
    -- for a variable pointer, a field that may point to any of several files: those files
    "V"? : (Multiple !{ "0" : { v : VEntry | File(v.file) } })
  }

  -- `^DD(f)`: the definition of the file `f`
  type FileDef = (f : num) => prf File(f) => {
    -- the header of the file, and below it:
    "0" : {
      @ : { h : FileHdr | true },
      -- the name of the file
      "NM" : { [nm : str+] FileName(f, nm) : "" },
      -- the fields that point to this file, as file `g` and field `m`
      "PT" : { [g : num, m : pos] File(g), Field(g, m), PointedBy(f, g, m) : str },
      -- the cross-references of this file by name, with the field `m` of `g` that sets each
      "IX" : { [x : str+, g : num, m : pos] File(g), Field(g, m), Xref(f, x, g, m) : str }
    },
    -- the fields by name
    "B" : { [l : Label, n : pos] Field(f, n), Label(f, n, l) : str },
    -- the fields by location (`GL` is for global location)
    "GL" : { [node : Node, loc : Loc, n : pos] Field(f, n), Stored(f, n, node, loc) : str },
    -- the fields that have cross-references
    "IX" : { [n : pos] Field(f, n), Indexed(f, n) : str },
    -- the required fields
    "RQ" : { [n : pos] Field(f, n), Required(f, n) : str },
    -- the subfiles, each with the multiple `n` that it belongs to
    "SB" : { [s : num, n : pos] Field(f, n), File(s), Sub(f, n, s) : "" },
    -- the fields themselves
    [n : pos] Field(f, n) : (FieldDef f n)
  }

  in

  -- the global `^DD`: one definition for each file and subfile
  { DD : { [f : num] File(f) : (FileDef f) } }

/--
info: File at ^DD(f)
FileName at ^DD(f,"0","NM",nm)
Field at ^DD(f,n)
Label at ^DD(f,"B",l,n)
Stored at ^DD(f,"GL",node,loc,n)
Required at ^DD(f,"RQ",n)
Indexed at ^DD(f,"IX",n)
Sub at ^DD(f,"SB",s,n)
PointedBy at ^DD(f,"0","PT",g,m)
Xref at ^DD(f,"0","IX",x,g,m)
-/
#guard_msgs in
#eval IO.println ("\n".intercalate
  ((List.range FileManDD.preds.length).map FileManDD.showLocation))

theorem loc_file : FileManDD.locate 0 = [.field "DD", .comp 0] := by decide
theorem loc_field : FileManDD.locate 2 = [.field "DD", .comp 0, .comp 1] := by decide
theorem loc_label : FileManDD.locate 3 = [.field "DD", .comp 0, .field "B", .comp 2, .comp 1] := by
  decide

theorem loc_stored : FileManDD.locate 4 =
    [.field "DD", .comp 0, .field "GL", .comp 2, .comp 3, .comp 1] := by decide

/-- The node in the location of a field header, `$PIECE($PIECE(v,"^",4),";",1)`. -/
def node (v : String) : String := projStr [] (some ';') (projStr ['^', '^', '^'] none v)

/-- What follows the node: `0`, `1^K:$L(X)>30 X`, `E1,30^…` or ` ^…`. -/
def position (v : String) : String := projStr [';'] none (projStr ['^', '^', '^'] none v)

section Observe

variable {ρ : Interp} {glo : Instance} (hρ : ρ.Sat FileManDD.preds)
  (hI : FileManDD.Conforms ρ glo)

include hρ hI

/-- `Field(f,n)` holds exactly when `$DATA(^DD(f,n))`, for a canonical number `f` and a positive
one `n`. The sort of `n` matters: `^DD(f,0)` and `^DD(f,"B")` may hold data too. -/
theorem field_iff {f n : String} (hf : isCanon false f.toList = true)
    (hn : isCanon true n.toList = true) :
    ρ.get 2 [f, n] ↔ glo.Active ["DD", f, n] := by
  simpa [loc_field, Obs.Seg.inst] using
    FileManDD.observe FileManDD.observable hρ hI (i := 2) rfl (ts := [f, n])
      (by simp [PredSig.Dom, PredSig.sorts, hf, hn])

/-- A subscript of `^DD(f)` at which there is data is the number of a field or one of the fixed
subscripts. -/
theorem subscript_cases {f t : String} (hfile : ρ.get 0 [f])
    (h : glo.Active ["DD", f, t]) :
    ρ.get 2 [f, t] ∨ t ∈ ["0", "B", "GL", "IX", "RQ", "SB"] := by
  rw [FileManDD.conforms_iff FileManDD.normalize_eq hρ] at hI
  have hadm : isCanon false f.toList = true := by
    simpa [PredSig.sorts] using ((hρ.get (i := 0) (P := "File") rfl).2.1 [f] hfile).1
  simp only [FileManDD.normalForm, NTy.Mem.record_iff] at hI
  have hdd := hI.2.2 _ (List.mem_singleton_self _)
  simp only [NTy.Mem.dict_iff] at hdd
  have hf := hdd.2.2 f (by simpa using hadm) (by simpa using hfile) trivial
  simp only [NTy.Mem.node_iff] at hf
  rcases hf.2.1 t (by simpa using h) with hl | ⟨F, hF, -, -, hg⟩
  · exact .inr (by simpa using hl)
  · simp only [List.mem_singleton] at hF
    subst hF
    exact .inl (by simpa using hg)

/-- The 0-node of a field holds a header. Its label, and its location if the field is stored, satisfy
the formulas of the schema. The location of a stored field is `node;position`, and every form of the
position but that of a computed field begins with the third subscript of the index `^DD(f,"GL")`. -/
theorem header {f n : String} (hfile : ρ.get 0 [f]) (hfield : ρ.get 2 [f, n]) :
    ∃ v, glo ["DD", f, n, "0"] = some v ∧ FileManDD.FieldHdr.Admits v ∧
      ρ.get 3 [f, n, projStr [] (some '^') v] ∧
      (FileManDD.Computed.Admits (position v) ∨
        ρ.get 4 [f, n, node v, projStr [] (some '^') (position v)]) := by
  have hN := (FileManDD.conforms_iff FileManDD.normalize_eq hρ glo).mp hI
  have hadm : isCanon false f.toList = true ∧ isCanon true n.toList = true := by
    simpa [PredSig.sorts] using ((hρ.get (i := 2) (P := "Field") rfl).2.1 [f, n] hfield).1
  simp only [FileManDD.normalForm, NTy.Mem.record_iff] at hN
  have hdd := hN.2.2 _ (List.mem_singleton_self _)
  simp only [NTy.Mem.dict_iff] at hdd
  have hf := hdd.2.2 f (by simpa using hadm.1) (by simpa using hfile) trivial
  rw [NTy.Mem.node_iff] at hf
  have hn := hf.2.2.2 _ (List.mem_singleton_self _) n (by simpa using hadm.2)
    (by simpa using hfield) trivial
  rw [NTy.Mem.node_iff] at hn
  have h0 := hn.2.2.1 _ (List.mem_singleton_self _)
  rw [NTy.Mem.refine_iff] at h0
  obtain ⟨v, hv, hadmit, h⟩ := h0
  simp only [List.forall_mem_cons, NClause.holds_cases] at h
  obtain ⟨hlabel, ⟨hmult, hpiece, hchars, -⟩, -⟩ := h
  refine ⟨v, by simpa using congrFun hv [], hadmit, by simpa using hlabel, ?_⟩
  -- the position has one of the four forms
  have hrest := StrSort.proj_admits (before := ['^', '^', '^']) (after := none)
    (d := .tuple "node" FileManDD.Node [(';', "pos", FileManDD.Position)]) (by decide) hadmit
  have hpos : FileManDD.Position.Admits (position v) :=
    StrSort.proj_admits (before := [';']) (after := none) (by decide) hrest
  rw [FileManDD.Position.eq_1] at hpos
  cases hpos with
  | union ha hm =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · have h0 : position v = "0" := by
        cases hm with | lit h => exact String.toList_inj.mp h
      have := hmult hm
      right
      rw [show projStr [] (some '^') (position v) = position v by rw [h0]; decide]
      simpa [node, position] using this
    · exact .inr (by simpa [node, position] using hpiece hm)
    · exact .inr (by simpa [node, position] using hchars hm)
    · exact .inl hm

/-- The label in the header, `$PIECE(v,"^",1)`, is a subscript of the index `^DD(f,"B")`, with the
number of the field below it. -/
theorem header_label_indexed {f n v : String} (hfile : ρ.get 0 [f]) (hfield : ρ.get 2 [f, n])
    (hv : glo ["DD", f, n, "0"] = some v) :
    glo.Active ["DD", f, "B", projStr [] (some '^') v, n] := by
  obtain ⟨v', hv', -, hlabel, -⟩ := header hρ hI hfile hfield
  obtain rfl : v = v' := by simpa [hv] using hv'
  simpa [loc_label, Obs.Seg.inst] using
    (FileManDD.observe FileManDD.observable hρ hI (i := 3) rfl
      ((hρ.get (i := 3) (P := "Label") rfl).2.1 _ hlabel).1).mp hlabel

/-- Unless the field is computed, its location is in the index `^DD(f,"GL")`, under the node and
then `$PIECE($PIECE(v,"^",4),";",2)`: `0` for a multiple, the number of the piece, or `E1,30`. -/
theorem header_location_indexed {f n v : String} (hfile : ρ.get 0 [f]) (hfield : ρ.get 2 [f, n])
    (hv : glo ["DD", f, n, "0"] = some v) (hs : ¬ FileManDD.Computed.Admits (position v)) :
    glo.Active ["DD", f, "GL", node v, projStr [] (some '^') (position v), n] := by
  obtain ⟨v', hv', -, -, hloc⟩ := header hρ hI hfile hfield
  obtain rfl : v = v' := by simpa [hv] using hv'
  have hloc := hloc.resolve_left hs
  simpa [loc_stored, Obs.Seg.inst] using
    (FileManDD.observe FileManDD.observable hρ hI (i := 4) rfl
      ((hρ.get (i := 4) (P := "Stored") rfl).2.1 _ hloc).1).mp hloc

end Observe

/-- A field header with the four `^`-pieces of the layout: the label, the type, an empty reference
and the location `SX;0`, that is, piece `0` of node `SX`. -/
example : FileManDD.FieldHdr.Admits "SKILL^3.01A^^SX;0" := by
  unfold StrSort.Admits
  rw [FileManDD.FieldHdr.eq_1]
  refine .tuple (l₁ := "SKILL".toList) (l₂ := "3.01A^^SX;0".toList)
    (.without (.strPlus (by simp)) (by decide)) ?_ (by decide)
  refine .tuple (l₁ := "3.01A".toList) (l₂ := "^SX;0".toList)
    (.without .str (by decide)) ?_ (by decide)
  refine .tuple (l₁ := []) (l₂ := "SX;0".toList) (.without .str (by decide)) ?_ (by decide)
  exact .field (.tuple (l₁ := "SX".toList) (l₂ := "0".toList)
    (.without (.strPlus (by simp)) (by decide)) (.field (.union (by simp) (.lit rfl))) (by decide))

/-- A header from the FileMan manual, of a field stored in piece `1` of node `0`, with an input
transform after the location. The input transform may contain `^`. -/
example : FileManDD.FieldHdr.Admits "SKILL^MF^^0;1^K:$L(X)>30!($L(X)<3) X" := by
  unfold StrSort.Admits
  rw [FileManDD.FieldHdr.eq_1]
  refine .tuple (l₁ := "SKILL".toList) (l₂ := "MF^^0;1^K:$L(X)>30!($L(X)<3) X".toList)
    (.without (.strPlus (by simp)) (by decide)) ?_ (by decide)
  refine .tuple (l₁ := "MF".toList) (l₂ := "^0;1^K:$L(X)>30!($L(X)<3) X".toList)
    (.without .str (by decide)) ?_ (by decide)
  refine .tuple (l₁ := []) (l₂ := "0;1^K:$L(X)>30!($L(X)<3) X".toList)
    (.without .str (by decide)) ?_ (by decide)
  refine .field (.tuple (l₁ := "0".toList) (l₂ := "1^K:$L(X)>30!($L(X)<3) X".toList)
    (.without (.strPlus (by simp)) (by decide)) (.field ?_) (by decide))
  exact .union (a := FileManDD.InPiece) (by simp [FileManDD.InPiece]) (.tuple (l₁ := "1".toList)
    (l₂ := "K:$L(X)>30!($L(X)<3) X".toList) (.num (by decide)) (.field .str) (by decide))

/-- The two headers above have the locations `SX;0` and `0;1`. -/
example : node "SKILL^3.01A^^SX;0" = "SX" ∧ position "SKILL^3.01A^^SX;0" = "0" ∧
    node "SKILL^MF^^0;1^K X" = "0" ∧ projStr [] (some '^') (position "SKILL^MF^^0;1^K X") = "1" := by
  decide

end Examples.DataDictionary
