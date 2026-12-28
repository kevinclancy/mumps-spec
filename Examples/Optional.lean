import SchemaTypes

/-!
# Optional fields at the end of a tuple

`tuple '^' { name : str, room? : str }` is a string that may stop before the field `room`: both
`ANN^12` and `ANN` are strings of this sort. MUMPS programs often leave out empty pieces at the end of a
string, because `$PIECE` reads a piece that is not there as the empty string. The field reads in the
same way here: in formulas, `s.room` is `$PIECE(s,"^",2)`, which is empty for `ANN`.

This gives three rules, tested below:

* only fields at the end can be optional, because a string cannot leave out a delimiter in the middle;
* the sort of an optional field must contain the empty string, because the field may read as that;
* a key cannot have optional fields.
-/

namespace Examples.Optional

open SchemaTypes SchemaTypes.Surface SchemaTypes.Surface.DSL

/-! ## Which fields can be optional -/

/-- info: schema of kind ** -/
#guard_msgs in
#check_schema { s : tuple '^' { name : (str+ without '^'), room? : (str without '^'), note? : str } | true }

-- With a delimiter after each field.
/-- info: schema of kind ** -/
#guard_msgs in
#check_schema { s : tuple { name : (str without '^') : '^', room? : (str without ';') : ';', note? : str } | true }

/-- error: the field 'name?' cannot be optional: no delimiter comes before it -/
#guard_msgs in
#check_schema { s : tuple '^' { name? : (str without '^'), room? : str } | true }

/-- error: the field 'note' comes after the optional field 'room', so it must be optional too: write 'note? : …' -/
#guard_msgs in
#check_schema { s : tuple '^' { name : (str without '^'), room? : (str without '^'), note : str } | true }

-- The empty string must have the sort of the field. A union may add it.
/-- error: in the refinement { s : tuple '^' { name : (str without '^'), age? : pos } | true }: the string sort tuple '^' { name : (str without '^'), age? : pos } is not well formed: the optional field age reads as the empty string when it is absent, but the empty string does not have the sort pos -/
#guard_msgs in
#check_schema { s : tuple '^' { name : (str without '^'), age? : pos } | true }

/-- info: schema of kind ** -/
#guard_msgs in
#check_schema { s : tuple '^' { name : (str without '^'), age? : (pos | "") } | true }

-- An optional field may be a tuple. Then the empty string must have the sort of that tuple, so all its
-- fields but the first must be optional too, and the first may be empty.
/-- info: schema of kind ** -/
#guard_msgs in
#check_schema { s : tuple '^' { name : (str without '^'), visit? : tuple ';' { day : (str without ';', '^'), hour? : (str without '^') } } | true }

/-- error: in the refinement { s : tuple '^' { name : (str without '^'), visit? : tuple ';' { day : (str without ';', '^'), hour : (str without '^') } } | true }: the string sort tuple '^' { name : (str without '^'), visit? : tuple ';' { day : (str without ';', '^'), hour : (str without '^') } } is not well formed: the optional field visit reads as the empty string when it is absent, but the empty string does not have the sort tuple ';' { day : (str without ';', '^'), hour : (str without '^') } -/
#guard_msgs in
#check_schema { s : tuple '^' { name : (str without '^'), visit? : tuple ';' { day : (str without ';', '^'), hour : (str without '^') } } | true }

/-- error: the field 'x?' cannot be optional: it is all that follows the tag -/
#guard_msgs in
#check_schema { s : tagged "E" { x? : str } | true }

/-- error: the field 'x?' cannot be optional: no delimiter comes before it -/
#guard_msgs in
#check_schema { s : tuple + { n : num, x? : (str from 'R') } | true }

/-- error: the sort of a key cannot have optional fields: two different keys could have the same fields -/
#guard_msgs in
#check_schema { a : { [k : tuple '^' { x : (str without '^'), y? : str }] : str } }

/-! ## Subsorting -/

-- Where a field may be absent, it may also always be present, but not the other way around.
/-- info: schema of kind ** -/
#guard_msgs in
#check_schema
  predicates P(s : tuple '^' { x : (str without '^'), y? : str }) end
  { v : { s : tuple '^' { x : (str without '^'), y : str } | P(s) },
    ps : { [n : tuple '^' { x : (str without '^'), y : str }] P(n) : "" } }

/-- error: in field v: in the refinement { s : tuple '^' { x : (str without '^'), y? : str } | P(s) }: argument s of P(s) has sort tuple '^' { x : (str without '^'), y? : str }, which is not a subsort of tuple '^' { x : (str without '^'), y : str } -/
#guard_msgs in
#check_schema
  predicates P(s : tuple '^' { x : (str without '^'), y : str }) end
  { v : { s : tuple '^' { x : (str without '^'), y? : str } | P(s) },
    ps : { [n : tuple '^' { x : (str without '^'), y : str }] P(n) : "" } }

/-! ## Telling alternatives apart -/

-- A string of `A` may stop before the `^`, so the `^` does not tell it apart from a string of `B`.
/-- error: in the refinement { s : (tuple '^' { x : (str without '^'), y? : str } | (str without '^')) | true }: the string sort (tuple '^' { x : (str without '^'), y? : str } | (str without '^')) is not well formed: the alternatives tuple '^' { x : (str without '^'), y? : str } and (str without '^') of a union may admit the same string (the prefixes "" and "" overlap), and neither has a character that the other excludes -/
#guard_msgs in
#check_schema
  sort A = tuple '^' { x : (str without '^'), y? : str }
  sort B = (str without '^')
  { s : (A | B) | true }

-- The first field still does.
/-- info: schema of kind ** -/
#guard_msgs in
#check_schema
  sort A = tuple '^' { x : "A", y? : str }
  sort B = tuple '^' { x : "B", y? : str }
  { s : (A | B) | true }

-- But `A` without its second field is the string "A". If the field were required, the two would be apart.
/-- error: in the refinement { s : (tuple '^' { x : "A", y? : str } | "A") | true }: the string sort (tuple '^' { x : "A", y? : str } | "A") is not well formed: the alternatives tuple '^' { x : "A", y? : str } and "A" of a union may admit the same string (the string "A" begins with the prefix "A"), and neither has a character that the other excludes -/
#guard_msgs in
#check_schema
  sort A = tuple '^' { x : "A", y? : str }
  { s : (A | "A") | true }

/-- info: schema of kind ** -/
#guard_msgs in
#check_schema
  sort A = tuple '^' { x : "A", y : str }
  { s : (A | "A") | true }

/-! ## Reading an absent field -/

/-- People, some with a room. A room lists the person who has it. -/
schema Rooms :=
  sort Person = tuple '^' { name : (str+ without '^'), room? : (pos | ""), note? : str }
  predicates
    -- there is a person with the number `i`
    Person(i : pos)
    -- the person `i` has the room `r`
    Room(i : pos, r : pos | Person(i)) where i -> r
  end
  { people : { [i : pos] Person(i) : { "0" : { p : Person | case p.room of
      | pos r => Room(i, r)
      | _ => true } } },
    rooms : { [r : pos, i : pos] Person(i), Room(i, r) : "" } }

/-- info: tuple '^' { name : (str+ without '^'), room? : (pos | ""), note? : str } -/
#guard_msgs in
#eval IO.println (Pretty.ppStrSort Rooms.Person)

example : Rooms.Person = .tuple "name" (.without .strPlus ['^'])
    [('^', true, "room", .union [.num true, .lit ""]), ('^', true, "note", .str)] := rfl

/-- A person without a room, and without the delimiters after the name. -/
example : Rooms.Person.Admits "ANN" := by
  unfold StrSort.Admits
  rw [Rooms.Person.eq_1]
  exact .stop (.without (.strPlus (by simp)) (by decide))

/-- A person with a room and no note. -/
example : Rooms.Person.Admits "ANN^12" := by
  unfold StrSort.Admits
  rw [Rooms.Person.eq_1]
  exact .tuple (l₁ := "ANN".toList) (l₂ := "12".toList) (.without (.strPlus (by simp)) (by decide))
    (.stop (.union (a := .num true) (by simp) (.num (by decide)))) (by decide)

/-- The field `room` is the second piece, whether or not it is there. -/
example : projStr ['^'] (some '^') "ANN^12" = "12" ∧ projStr ['^'] (some '^') "ANN" = "" ∧
    projStr ['^', '^'] none "ANN^12" = "" := by decide

/-- For every string of the sort, a field has the sort that it is given, also when it is absent. -/
example {s : String} (h : Rooms.Person.Admits s) :
    (StrSort.union [.num true, .lit ""]).Admits (projStr ['^'] (some '^') s) :=
  StrSort.proj_admits (c := Rooms.Person) (by decide) h

end Examples.Optional
