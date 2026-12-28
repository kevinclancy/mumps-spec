import SchemaTypes

/-!
# Flag sets, and numbers followed by strings

Two sorts for strings that pack several things together without a delimiter:

* `(c from 'a', 'b')` is `c` restricted to strings made of the listed characters. It is the opposite
  of `(c without 'a', 'b')`. With `c = str` it is a set of flags, a character each. The convention is
  to explain each flag in a comment above the sort.
* `tuple + { n : num, x : c }` is a number followed directly by a string, such as `200'`. It is named
  after the unary `+` of MUMPS, which reads the number at the beginning of a string: the field `n` of
  the string `s` is `+s`, and `x` is the rest.
* `tagged "E" { x : c }` is a fixed string followed directly by a string of `c`, such as `E1,30`. It is
  short for a tuple, so the checker and the semantics do not know about it.

`FileManDD` uses the first two for the type of a field, such as `RP200'X`.
-/

namespace Examples.Flags

open SchemaTypes SchemaTypes.Surface SchemaTypes.Surface.DSL

/-! ## `from` -/

/-- info: schema of kind ** -/
#guard_msgs in
#check_schema
  sort Flags = (str from 'R', 'M', '*', '\'')
  { "0" : { f : Flags | true } }

/-- info: schema of kind ** -/
#guard_msgs in
#check_schema { s : (num from 'a') | true }

-- Delimiters: a set of flags may be a field if the delimiter is not one of the flags.
/-- info: schema of kind ** -/
#guard_msgs in
#check_schema { s : tuple 'P' { l : (str from 'R', 'M'), r : str } | true }

/-- error: in the refinement { s : tuple 'P' { l : (str from 'R', 'P'), r : str } | true }: the string sort tuple 'P' { l : (str from 'R', 'P'), r : str } is not well formed: the field l of sort (str from 'R', 'P') may contain its delimiter 'P', so a tuple cannot be split into its fields -/
#guard_msgs in
#check_schema { s : tuple 'P' { l : (str from 'R', 'P'), r : str } | true }

-- Subsorting: fewer flags, and flags among strings without a character.
/-- info: schema of kind * -/
#guard_msgs in
#check_schema
  predicates P(x : (str from 'R', 'M', 'X')) end
  { a : { [x : (str from 'M', 'R')] P(x) : str } }

/-- info: schema of kind * -/
#guard_msgs in
#check_schema
  predicates P(x : (str without '^')) end
  { a : { [x : (str from 'M', 'R')] P(x) : str } }

/-- error: in field a: in the dictionary over x: argument x of P(x) has sort (str from 'M', 'R'), which is not a subsort of (str from 'M') -/
#guard_msgs in
#check_schema
  predicates P(x : (str from 'M')) end
  { a : { [x : (str from 'M', 'R')] P(x) : str } }

/-! ## `tuple +` -/

/-- info: schema of kind ** -/
#guard_msgs in
#check_schema { s : tuple + { file : pos, flags : (str from 'X', '\'') } | true }

-- The rest must not continue the number.
/-- error: in the refinement { s : tuple + { file : pos, flags : str } | true }: the string sort tuple + { file : pos, flags : str } is not well formed: the field flags of sort str may begin with '0', so it is not clear where the number file before it ends -/
#guard_msgs in
#check_schema { s : tuple + { file : pos, flags : str } | true }

/-- error: in the refinement { s : tuple + { file : pos, flags : (str from 'X', 'E') } | true }: the string sort tuple + { file : pos, flags : (str from 'X', 'E') } is not well formed: the field flags of sort (str from 'X', 'E') may begin with 'E', so it is not clear where the number file before it ends -/
#guard_msgs in
#check_schema { s : tuple + { file : pos, flags : (str from 'X', 'E') } | true }

/-- error: in the refinement { s : tuple + { file : pos, more : num } | true }: the string sort tuple + { file : pos, more : num } is not well formed: the field more of sort num may begin with '0', so it is not clear where the number file before it ends -/
#guard_msgs in
#check_schema { s : tuple + { file : pos, more : num } | true }

-- The first field must be a number, there are two fields, and there is no delimiter.
/-- error: the first field of 'tuple +' is a number: 'file' must have the sort num or pos, not str -/
#guard_msgs in
#check_schema { s : tuple + { file : str, flags : (str from 'X') } | true }

/-- error: 'tuple +' has two fields: a number, and what follows it -/
#guard_msgs in
#check_schema { s : tuple + { file : pos } | true }

/-- info: schema of kind ** -/
#guard_msgs in
#check_schema { s : tuple '+' { file : pos, flags : (str from 'X') } | true }

/-! ## Telling alternatives apart -/

-- By a character that one alternative always contains and the other excludes.
/-- info: schema of kind ** -/
#guard_msgs in
#check_schema
  sort A = tuple 'P' { l : (str from 'R'), r : str }
  sort B = (str from 'R', 'F')
  { s : (A | B) | true }

-- By the first character.
/-- info: schema of kind ** -/
#guard_msgs in
#check_schema
  sort A = tuple 'P' { l : (str from 'R'), r : str }
  sort B = tuple 'P' { l : tuple + { n : pos, x : (str from 'R') }, r : str }
  { s : (A | B) | true }

-- Not at all: `RP` is a string of both.
/-- error: in the refinement { s : (tuple 'P' { l : (str from 'R'), r : str } | (str from 'R', 'P')) | true }: the string sort (tuple 'P' { l : (str from 'R'), r : str } | (str from 'R', 'P')) is not well formed: the alternatives tuple 'P' { l : (str from 'R'), r : str } and (str from 'R', 'P') of a union may admit the same string (the prefixes "" and "" overlap), and neither has a character that the other excludes -/
#guard_msgs in
#check_schema
  sort A = tuple 'P' { l : (str from 'R'), r : str }
  sort B = (str from 'R', 'P')
  { s : (A | B) | true }

/-! ## Fields in formulas -/

/-- The fields of a `tuple +` may be used in formulas: `h.r.n` is the number after the `P`. -/
schema Links :=
  -- `RP200X`: a link to 200. `R` is for required, and `X` for not editable.
  sort Link = tuple 'P' { l : (str from 'R'), r : tuple + { n : pos, x : (str from 'X') } }
  sort Text = (str from 'R', 'F', 'X')
  predicates
    Item(i : pos)
    From(j : pos, i : pos | Item(j), Item(i)) where i -> j
  end
  { items : { [i : pos] Item(i) : {
      "0" : { h : (Link | Text) | case h of
        | Link k => Item(k.r.n), From(k.r.n, i)
        | _ => true },
      "PT" : { [k : pos] Item(k), From(i, k) : "" } } } }

/-- info: predicates Item(i : pos) From(j : pos, i : pos | Item(j), Item(i)) where i -> j end { items : { [i : pos] Item(i) : { "0" : { h : (tuple 'P' { l : (str from 'R'), r : tuple + { n : pos, x : (str from 'X') } } | (str from 'R', 'F', 'X')) | case h of | tuple 'P' { l : (str from 'R'), r : tuple + { n : pos, x : (str from 'X') } } k => Item(k.r.n), From(k.r.n, i) | (str from 'R', 'F', 'X') => true }, PT : { [k : pos] Item(k), From(i, k) : "" } } } } -/
#guard_msgs in
#eval IO.println (toString Links)

/--
info: {
  items : { [i : pos] Item(i) : {
    "0" : { h : (tuple 'P' { l : (str from 'R'), r : tuple + { n : pos, x : (str from 'X') } } | (str from 'R', 'F', 'X')) | case h of | tuple 'P' { l : (str from 'R'), r : tuple + { n : pos, x : (str from 'X') } } k => Item(k.r.n), From(k.r.n, i) | (str from 'R', 'F', 'X') => true },
    PT : { [k : pos] Item(k), From(i, k) : "" }
  } }
}
-/
#guard_msgs in
#eval IO.println Links.showNormalForm

theorem loc_from : Links.locate 1 = [.field "items", .comp 0, .field "PT", .comp 1] := by decide

/-- The item that a link refers to lists the link in its index `"PT"`. The premise is that the value
contains a `P`: then it is a link, because no string of the sort `Text` does. -/
theorem link_indexed {ρ : Interp} {glo : Instance} (hρ : ρ.Sat Links.preds)
    (hI : Links.Conforms ρ glo) {i v : String} (hi : ρ.get 0 [i])
    (hv : glo ["items", i, "0"] = some v) (hp : 'P' ∈ v.toList) :
    glo.Active ["items", plusStr (projStr ['P'] none v), "PT", i] := by
  have hN := (Links.conforms_iff Links.normalize_eq hρ glo).mp hI
  have hadm : isCanon true i.toList = true := by
    simpa [PredSig.sorts] using ((hρ.get (i := 0) (P := "Item") rfl).2.1 [i] hi).1
  simp only [Links.normalForm, NTy.Mem.record_iff] at hN
  have hitems := hN.2.2 _ (List.mem_singleton_self _)
  rw [NTy.Mem.dict_iff] at hitems
  have hitem := hitems.2.2 i (by simpa using hadm) (by simpa using hi) trivial
  rw [NTy.Mem.record_iff] at hitem
  have h0 := hitem.2.2 _ List.mem_cons_self
  rw [NTy.Mem.refine_iff] at h0
  obtain ⟨v', hv', hadmit, hcase⟩ := h0
  obtain rfl : v = v' := by simpa [hv] using congrFun hv' []
  simp only [List.forall_mem_cons, NClause.holds_cases] at hcase
  -- a string with a `P` is not one of the sort `Text`
  have hlink : Links.Link.Admits v := by
    cases hadmit with
    | union ha hm =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hm
      · cases hm with | only _ h => exact absurd (h 'P' hp) (by decide)
  have hfrom : ρ.get 1 [plusStr (projStr ['P'] none v), i] := by
    simpa using (hcase.1.1 hlink).2.1
  simpa [loc_from, Obs.Seg.inst] using
    (Links.observe Links.observable hρ hI (i := 1) rfl
      ((hρ.get (i := 1) (P := "From") rfl).2.1 _ hfrom).1).mp hfrom

/-! ## The strings of the sorts -/

-- `apart` finds the character or compares the first ones.
example : StrSort.apart (.tuple "l" (.only .str ['R']) [('P', false, "r", .str)]) (.only .str ['R']) = true := by
  decide

example : plusStr "200'X" = "200" ∧ afterNumStr "200'X" = "'X" := by decide
example : plusStr "120.505" = "120.505" ∧ afterNumStr "120.505" = "" := by decide
-- Unary `+` drops leading and trailing zeros, but the numbers of the sort have none, so there is
-- nothing to drop.
example : ¬ (StrSort.numTuple "n" true "x" (.only .str ['X'])).Admits "0200X" := by
  intro h
  have hw : (StrSort.numTuple "n" true "x" (.only .str ['X'])).Wf := .numTuple (.only .str) (by decide)
  exact absurd (hw.numTuple_split h).1 (by decide)

/-! ## `tagged` -/

/-- A tag may have several characters, and may repeat one. The sorts are told apart by their tags, and a
formula names the field without the tag. -/
schema Tags :=
  sort One = tagged "E" { range : tuple ',' { first : pos, last : pos } }
  sort AB = tagged "AB" { n : pos }
  sort AC = tagged "AC" { n : pos }
  sort AA = tagged "AA" { n : pos }
  predicates
    Item(i : pos)
  end
  { items : { [i : pos] Item(i) : "" },
    uses : { [k : (One | AB | AC | AA)] : { v : (One | AB | AC | AA) | case v of
      | One e => Item(e.range.first)
      | AB b => Item(b.n)
      | _ => true } } }

-- `tagged` is short for a tuple in which each character of the tag ends an empty field.
example : Tags.AB = .tuple "_" (.lit "") [('A', false, "_", .lit ""), ('B', false, "n", .num true)] := rfl

example : Tags.AB.Admits "AB12" := by
  unfold StrSort.Admits
  rw [Tags.AB.eq_1]
  exact .tuple (l₁ := []) (l₂ := "B12".toList) (.lit rfl)
    (.tuple (l₁ := []) (l₂ := "12".toList) (.lit rfl) (.field (.num (by decide))) (by decide))
    (by decide)

/-- info: tagged "AB" { n : pos } tagged "E" { range : tuple ',' { first : pos, last : pos } } -/
#guard_msgs in
#eval IO.println (Pretty.ppStrSort Tags.AB ++ " " ++ Pretty.ppStrSort Tags.One)

/-- error: a tag cannot be the empty string -/
#guard_msgs in
#check_schema { s : tagged "" { x : str } | true }

/-- error: 'tagged' has one field, which is what follows the tag; for more fields, give it the sort of a tuple -/
#guard_msgs in
#check_schema { s : tagged "E" { x : pos, y : str } | true }

/-- error: the field of 'tagged' is not followed by a delimiter -/
#guard_msgs in
#check_schema { s : tagged "E" { x : pos : ',' } | true }

/-- error: in the refinement { s : (tagged "A" { x : str } | tagged "AB" { x : str }) | true }: the string sort (tagged "A" { x : str } | tagged "AB" { x : str }) is not well formed: the alternatives tagged "A" { x : str } and tagged "AB" { x : str } of a union may admit the same string (the prefixes "A" and "AB" overlap), and neither has a character that the other excludes -/
#guard_msgs in
#check_schema { s : (tagged "A" { x : str } | tagged "AB" { x : str }) | true }

/-- error: 's' has no field 'y': its sort is tagged "E" { x : pos }, whose fields are x -/
#guard_msgs in
#check_schema predicates P(n : pos) end
  { ps : { [n : pos] P(n) : "" }, a : { s : tagged "E" { x : pos } | P(s.y) } }

end Examples.Flags
