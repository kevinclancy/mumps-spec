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
* The second piece of `^DD(f,n,0)` packs the type of the field and its flags into one string, as in
  `RP200'`: a required pointer to file 200. The sort `Pointer` splits it as FileMan does, with
  `+$PIECE(s,"P",2)`, and a `case` says that the field is listed in the index `^DD(200,0,"PT")`
  (`header_pointer_indexed`).

FileMan's `^DD` has more nodes than these; `doc/dd-translation.tex` lists them. A *file* is
FileMan's name for a table, a *field* for a column, and a *subfile* is a table nested in the records
of another. The word *header* means the string at a node `0`.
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

  -- `^DD(f,0)`: the header of a file
  sort FileHdr = tuple '^' {
    -- the name of the file
    name : Piece,
    -- flags of the file
    flags : Piece,
    -- the highest field number in use
    last : Piece,
    -- the number of fields
    count : str
  }

  -- What follows `node;` in the header of a field: the position, and the input transform, if any.
  -- An input transform is M code that checks a value typed by a user, and kills `X` if it is bad.
  -- The next four sorts are the four forms that this can take.

  -- a multiple, a field with many entries, which are the records of a subfile: `SX;0`
  sort InMultiple = "0"
  -- a field in a `^`-piece of the node: `0;1^K:$L(X)>30 X`
  sort InPiece = tuple '^' {
    -- the number of the piece
    piece : pos,
    -- the input transform
    transform : str
  }
  -- a field in a range of characters of the node: `0;E1,30^K:$L(X)>30 X`
  sort InChars = tuple '^' {
    -- the characters, such as `E1,30`. The letter `E` is for `$EXTRACT`, which reads them.
    chars : tagged "E" {
      -- the characters without the `E`, such as `1,30`
      range : tuple ',' {
        -- the position of the first character
        first : pos,
        -- the position of the last character
        last : pos
      }
    },
    -- the input transform
    transform : str
  }
  -- a field that is not stored but computed by M code: ` ; ^S X=...`
  sort Computed = tuple '^' {
    -- a space, where other fields have their position
    blank : " ",
    -- the M code that computes the value and leaves it in `X`
    code : str
  }
  -- one of the four forms above
  sort Position = | InMultiple | InPiece | InChars | Computed

  -- What follows are the forms of the second piece of `^DD(f,n,0)`: the type of the field and its
  -- flags, a character each. FileMan asks whether a character occurs in the string, as in `s["R"`,
  -- so types and flags use different characters. Case matters.

  -- A pointer: a field that holds the number of an entry of another file. `RP200'X` is a required
  -- pointer to file 200.
  sort Pointer = tuple 'P' {
    -- the flags before the type:
    --   `R`  the field is required
    --   `M`  the user is asked for another entry after each one (only in a multiple)
    --   `*`  a screen restricts the entries that may be chosen
    -- A few fields have `'`, `X`, `I` or `O` here instead of after the type.
    before : (str from 'R', 'M', '*', '\'', 'X', 'I', 'O'),
    -- what follows the `P`
    rest : tuple + {
      -- the number of the file that the field points to, `+$PIECE(s,"P",2)`
      file : pos,
      -- the flags after the type:
      --   `'`  the user may not add a new entry to the other file (no LAYGO)
      --   `X`  the definition may not be edited, because its input transform was edited by hand
      --   `I`  the value may not be edited
      --   `O`  the field has an output transform, M code that changes how the value is shown
      --   `a`  changes are always audited
      --   `e`  changes are audited when the value is edited or deleted
      after : (str from '\'', 'X', 'I', 'O', 'a', 'e')
    }
  }
  -- A multiple of pointers: a multiple in whose subfile the field .01 is a pointer, such as
  -- `120.505P`. Here the number is that of the subfile. The file pointed to is in the subfile.
  sort PointerMultiple = tuple 'P' {
    -- what comes before the `P`
    sub : tuple + {
      -- the number of the subfile
      file : pos,
      -- flags of the multiple:
      --   `A`  the user is not asked to confirm a new entry
      --   `I`  the value may not be edited
      before : (str from 'A', 'I')
    },
    -- the flags after the type: `A` and `I` as above, and `O`, an output transform
    after : (str from 'A', 'I', 'O')
  }
  -- Every other field: `RF` is required free text, `NJ3,0` a number of up to 3 digits, and `3.01A`
  -- a multiple with the subfile 3.01.
  -- Types:
  --   `F`  free text                      `S`  a code from a set of codes
  --   `N`  a number                       `D`  a date
  --   `W`  word processing: lines of text `K`  M code
  --   `V`  a variable pointer, which may point to any of several files
  --   `C`  computed, not stored; `BC` true or false, `DC` a date, `Cm` several lines
  --   `B`, `m`  only with `C`, as above
  --   `p`  computed, with a pointer to the file whose number follows
  --   `t`  a data type defined by the site, with its number
  -- Flags, besides those of a pointer (`R`, `M`, `*`, `'`, `X`, `I`, `O`, `a`, `e`):
  --   `A`  the user is not asked to confirm a new entry (of a multiple)
  --   `J`  the width for printing, and the number of decimals: `J8,2`
  --   `L`  lines of text are printed as they are, without word wrap
  --   `x`  a `|` in lines of text is printed as it is
  -- Digits, `.` and `,` belong to a subfile number, or to `J`, `p` or `t`.
  sort NotPointer = (str from 'F', 'S', 'N', 'D', 'W', 'K', 'V', 'C', 'B', 'm', 'p', 't',
                              'R', 'M', '*', '\'', 'X', 'I', 'O', 'a', 'e', 'A', 'J', 'L', 'x',
                              '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '.', ',')
  -- one of the three forms above. A pointer contains a `P`, and begins with a flag or the `P`. A
  -- multiple of pointers contains a `P` too, but begins with a number.
  sort Spec = | Pointer | PointerMultiple | NotPointer

  -- `^DD(f,n,0)`: the header of a field
  sort FieldHdr = tuple '^' {
    -- the name of the field
    label : Label,
    -- its data type and flags, such as `RF` (required, free text) or `P200'` (pointer to file 200)
    spec : Spec,
    -- for a pointer, the global it points to; for a set of codes, the codes and their meanings, such
    -- as `M:MALE;F:FEMALE`; otherwise empty
    ref : Piece,
    -- where the field is stored, and what follows that
    rest : tuple ';' {
      -- the node that holds the field, in each record of the file
      node : Node,
      -- the place of the field in that node, and the input transform or the code of a computed field
      pos : Position
    }
  }

  -- the header of a list: `^.1^3^2` for a list of 2 entries, to which entry 3 was the last added, and
  -- `^^3^3^2940908^` for 3 lines of text
  sort ListHdr = tuple '^' {
    -- the place of the name in the header of a whole file; empty for a list inside a record
    name : "",
    -- the number of the subfile that describes the entries, sometimes with flags, such as `3.01A`;
    -- often empty for lines of text
    subfile : Piece,
    -- the number of the entry added last, or of the last line of text
    last : Piece,
    -- the number of entries or lines; for lines of text, then the date of the last edit. The schema
    -- does not say that the number is right.
    rest : str
  }

  -- `^DD(f,n,1,k,0)`: the header of a cross-reference, such as `3^B`
  sort XrefHdr = tuple '^' {
    -- the file that the cross-reference belongs to
    file : num,
    -- its name, sometimes followed by its type and more
    rest : str
  }

  -- yes or no
  sort YN = | "y" | "n"
  -- `^DD(f,n,"V",k,0)`: one of the files that a variable pointer may point to
  sort VEntry = tuple '^' {
    -- the number of that file
    file : num,
    -- the message that describes the file to the user
    msg : Piece,
    -- the place of the file in the order in which the files are searched
    order : Piece,
    -- the prefix that a user types to select this file
    pfx : Piece,
    -- whether a screen restricts the entries that may be chosen
    screen : YN,
    -- whether the user may add a new entry to the file (LAYGO)
    laygo : YN
  }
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

  -- FileMan's layout of a list, also used inside `^DD`
  type Multiple = (T :: *) => {
    -- the header of the list
    "0"? : { h : ListHdr | true },
    -- the entries, numbered 1, 2, …
    [k : pos] : T
  }
  -- lines of text (a word-processing field)
  type Lines = (Multiple !{
    -- the text of the line
    "0" : str
  })

  -- `^DD(f,n)`: the definition of the field `n` of the file `f`
  type FieldDef = (f : num) => prf File(f) => (n : pos) => prf Field(f, n) => {
    -- the header: name, type, what it refers to, location and input transform. A pointer is listed
    -- under the file it points to, and a field that is stored in the index of locations.
    "0" : { h : FieldHdr | Label(f, n, h.label),
      (case h.spec of
      | Pointer p => File(p.rest.file), PointedBy(p.rest.file, f, n)
      | _ => true),
      case h.rest.pos of
      | InMultiple m => Stored(f, n, h.rest.node, m)
      | InPiece p => Stored(f, n, h.rest.node, p.piece)
      | InChars c => Stored(f, n, h.rest.node, c.chars)
      | Computed => true },
    -- the cross-references of the field; for each one:
    "1"? : (Multiple !{
      -- its header: the file it belongs to, and its name
      "0" : { x : XrefHdr | File(x.file) },
      -- the set logic: M code that runs when the field is given a value
      "1"? : str,
      -- the kill logic: M code that runs when the value is changed or deleted
      "2"? : str
    }),
    -- the help prompt: a line of help shown to a user who enters the field
    "3"? : str,
    -- executable help: M code that runs when the user asks for help
    "4"? : str,
    -- read access: the FileMan access codes of the users who may see the field
    "8"? : str,
    -- delete access: the access codes of the users who may delete its value
    "8.5"? : str,
    -- write access: the access codes of the users who may enter or change its value
    "9"? : str,
    -- the description of the field, for its documentation
    "21"? : Lines,
    -- whether changes of the field are audited
    "AUDIT"? : { a : Audit | true },
    -- the date on which this definition was last edited, in FileMan's form, such as `3240131`
    "DT"? : num,
    -- for a variable pointer, a field that may point to any of several files: those files
    "V"? : (Multiple !{
      -- the file, and how it is offered to the user
      "0" : { v : VEntry | File(v.file) }
    })
  }

  -- `^DD(f)`: the definition of the file `f`
  type FileDef = (f : num) => prf File(f) => {
    -- the header of the file, with more about the file below it
    "0" : {
      -- the header itself, the value of `^DD(f,0)`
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

theorem loc_pointedBy : FileManDD.locate 8 =
    [.field "DD", .comp 0, .field "0", .field "PT", .comp 1, .comp 2] := by decide
theorem loc_stored : FileManDD.locate 4 =
    [.field "DD", .comp 0, .field "GL", .comp 2, .comp 3, .comp 1] := by decide

/-- The node in the location of a field header, `$PIECE($PIECE(v,"^",4),";",1)`. -/
def node (v : String) : String := projStr [] (some ';') (projStr ['^', '^', '^'] none v)

/-- What follows the node: `0`, `1^K:$L(X)>30 X`, `E1,30^…` or ` ^…`. -/
def position (v : String) : String := projStr [';'] none (projStr ['^', '^', '^'] none v)

/-- The file that a pointer refers to, by the header of the field: `+$PIECE($PIECE(v,"^",2),"P",2)`.
Unary `+` reads the number at the beginning of a string. -/
def target (v : String) : String := plusStr (projStr ['P'] none (projStr ['^'] (some '^') v))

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

/-- The 0-node of a field holds a header. Its label, the file it points to if it is a pointer, and its
location if the field is stored, satisfy the formulas of the schema. The location of a stored field is
`node;position`, and every form of the position but that of a computed field begins with the third
subscript of the index `^DD(f,"GL")`. -/
theorem header {f n : String} (hfile : ρ.get 0 [f]) (hfield : ρ.get 2 [f, n]) :
    ∃ v, glo ["DD", f, n, "0"] = some v ∧ FileManDD.FieldHdr.Admits v ∧
      ρ.get 3 [f, n, projStr [] (some '^') v] ∧
      (FileManDD.Pointer.Admits (projStr ['^'] (some '^') v) → ρ.get 8 [target v, f, n]) ∧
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
  obtain ⟨hlabel, ⟨hpointer, -⟩, ⟨hmult, hpiece, hchars, -⟩, -⟩ := h
  refine ⟨v, by simpa using congrFun hv [], hadmit, by simpa using hlabel,
    fun hp => by simpa [target] using (hpointer hp).2.1, ?_⟩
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
  obtain ⟨v', hv', -, hlabel, -, -⟩ := header hρ hI hfile hfield
  obtain rfl : v = v' := by simpa [hv] using hv'
  simpa [loc_label, Obs.Seg.inst] using
    (FileManDD.observe FileManDD.observable hρ hI (i := 3) rfl
      ((hρ.get (i := 3) (P := "Label") rfl).2.1 _ hlabel).1).mp hlabel

/-- Unless the field is computed, its location is in the index `^DD(f,"GL")`, under the node and
then `$PIECE($PIECE(v,"^",4),";",2)`: `0` for a multiple, the number of the piece, or `E1,30`. -/
theorem header_location_indexed {f n v : String} (hfile : ρ.get 0 [f]) (hfield : ρ.get 2 [f, n])
    (hv : glo ["DD", f, n, "0"] = some v) (hs : ¬ FileManDD.Computed.Admits (position v)) :
    glo.Active ["DD", f, "GL", node v, projStr [] (some '^') (position v), n] := by
  obtain ⟨v', hv', -, -, -, hloc⟩ := header hρ hI hfile hfield
  obtain rfl : v = v' := by simpa [hv] using hv'
  have hloc := hloc.resolve_left hs
  simpa [loc_stored, Obs.Seg.inst] using
    (FileManDD.observe FileManDD.observable hρ hI (i := 4) rfl
      ((hρ.get (i := 4) (P := "Stored") rfl).2.1 _ hloc).1).mp hloc

/-- If a field is a pointer, the index `^DD(g,0,"PT")` of the file `g` that it points to contains the
field, where `g` is `+$PIECE($PIECE(v,"^",2),"P",2)`. -/
theorem header_pointer_indexed {f n v : String} (hfile : ρ.get 0 [f]) (hfield : ρ.get 2 [f, n])
    (hv : glo ["DD", f, n, "0"] = some v)
    (hp : FileManDD.Pointer.Admits (projStr ['^'] (some '^') v)) :
    glo.Active ["DD", target v, "0", "PT", f, n] := by
  obtain ⟨v', hv', -, -, hpt, -⟩ := header hρ hI hfile hfield
  obtain rfl : v = v' := by simpa [hv] using hv'
  have hpt := hpt hp
  simpa [loc_pointedBy, Obs.Seg.inst] using
    (FileManDD.observe FileManDD.observable hρ hI (i := 8) rfl
      ((hρ.get (i := 8) (P := "PointedBy") rfl).2.1 _ hpt).1).mp hpt

end Observe

/-- `RP200'X` is a pointer, and the number that `+$PIECE(s,"P",2)` reads from it is `200`. -/
example : FileManDD.Pointer.Admits "RP200'X" := by
  unfold StrSort.Admits
  rw [FileManDD.Pointer.eq_1]
  exact .tuple (l₁ := "R".toList) (l₂ := "200'X".toList) (.only .str (by decide))
    (.field (.numTuple (l₁ := "200".toList) (l₂ := "'X".toList) (by decide)
      (.only .str (by decide)) (by decide))) (by decide)
example : target "PATIENT^RP200'X^DPT(^0;2^Q" = "200" := by decide

/-- A field header with the four `^`-pieces of the layout: the label, the type, an empty reference
and the location `SX;0`, that is, piece `0` of node `SX`. -/
example : FileManDD.FieldHdr.Admits "SKILL^3.01A^^SX;0" := by
  unfold StrSort.Admits
  rw [FileManDD.FieldHdr.eq_1]
  refine .tuple (l₁ := "SKILL".toList) (l₂ := "3.01A^^SX;0".toList)
    (.without (.strPlus (by simp)) (by decide)) ?_ (by decide)
  refine .tuple (l₁ := "3.01A".toList) (l₂ := "^SX;0".toList)
    (.union (a := FileManDD.NotPointer) (by simp [FileManDD.NotPointer])
      (.only .str (by decide))) ?_ (by decide)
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
    (.union (a := FileManDD.NotPointer) (by simp [FileManDD.NotPointer])
      (.only .str (by decide))) ?_ (by decide)
  refine .tuple (l₁ := []) (l₂ := "0;1^K:$L(X)>30!($L(X)<3) X".toList)
    (.without .str (by decide)) ?_ (by decide)
  refine .field (.tuple (l₁ := "0".toList) (l₂ := "1^K:$L(X)>30!($L(X)<3) X".toList)
    (.without (.strPlus (by simp)) (by decide)) (.field ?_) (by decide))
  exact .union (a := FileManDD.InPiece) (by simp [FileManDD.InPiece]) (.tuple (l₁ := "1".toList)
    (l₂ := "K:$L(X)>30!($L(X)<3) X".toList) (.num (by decide)) (.field .str) (by decide))

/-- The header of a list of two entries, to which entry `3` was the last added. -/
example : FileManDD.ListHdr.Admits "^.1^3^2" := by
  unfold StrSort.Admits
  rw [FileManDD.ListHdr.eq_1]
  refine .tuple (l₁ := []) (l₂ := ".1^3^2".toList) (.lit rfl) ?_ (by decide)
  refine .tuple (l₁ := ".1".toList) (l₂ := "3^2".toList) (.without .str (by decide)) ?_ (by decide)
  exact .tuple (l₁ := "3".toList) (l₂ := "2".toList) (.without .str (by decide)) (.field .str)
    (by decide)

/-- The header of three lines of text, with the date of the last edit. -/
example : FileManDD.ListHdr.Admits "^^3^3^2940908^" := by
  unfold StrSort.Admits
  rw [FileManDD.ListHdr.eq_1]
  refine .tuple (l₁ := []) (l₂ := "^3^3^2940908^".toList) (.lit rfl) ?_ (by decide)
  refine .tuple (l₁ := []) (l₂ := "3^3^2940908^".toList) (.without .str (by decide)) ?_ (by decide)
  exact .tuple (l₁ := "3".toList) (l₂ := "3^2940908^".toList) (.without .str (by decide))
    (.field .str) (by decide)

/-- The two field headers above have the locations `SX;0` and `0;1`. -/
example : node "SKILL^3.01A^^SX;0" = "SX" ∧ position "SKILL^3.01A^^SX;0" = "0" ∧
    node "SKILL^MF^^0;1^K X" = "0" ∧ projStr [] (some '^') (position "SKILL^MF^^0;1^K X") = "1" := by
  decide

end Examples.DataDictionary
