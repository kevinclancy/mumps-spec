import SchemaTypes

/-!
# Canonical numbers

The sort `num` admits the MUMPS canonical numbers, and `pos` the positive ones (`isCanon`). This
file tests which strings they admit, their place in the subsort order, and which sorts are told
apart from them, in unions and in node types.

A key family over `pos` can stand beside the label `"0"` and beside labels that are not numbers.
No other sort of field numbers can: numbers such as `.01`, `1` and `2.5` have no common prefix.
`Examples/DataDictionary.lean` uses this for the layout of FileMan's `^DD`.
-/

namespace Examples.Numbers

open SchemaTypes SchemaTypes.Surface SchemaTypes.Surface.DSL

/-! ## The strings of the sorts -/

/-- The strings of `num` and those of `pos`, from a list. -/
def sift (l : List String) : List String × List String :=
  (l.filter (isCanon false ·.toList), l.filter (isCanon true ·.toList))

example : sift ["0", "1", "10", "100.5", ".01", ".5", "2.5", "10.01", "-1", "-.5", "3050101.12"] =
    (["0", "1", "10", "100.5", ".01", ".5", "2.5", "10.01", "-1", "-.5", "3050101.12"],
     ["1", "10", "100.5", ".01", ".5", "2.5", "10.01", "3050101.12"]) := by decide

-- Not canonical: redundant zeros and points, signs that MUMPS would remove, exponents.
example : sift ["", "-", ".", "00", "01", "0.5", "1.", "1.0", "1.50", ".0", "-0", "+1", "--1",
    "1E3", "1.2.3", " 1", "B", "IX"] = ([], []) := by decide

example : (StrSort.num true).Admits ".01" := by simp; decide
example : ¬ (StrSort.num true).Admits "0" := by simp; decide

/-! ## Subsorting -/

example : StrSort.num true ≤ .num false := by decide
example : StrSort.num false ≤ .strPlus := by decide
example : ¬ StrSort.num false ≤ .num true := by decide
example : ¬ StrSort.strPlus ≤ .num false := by decide
-- A literal is a subsort if it is a canonical number, and a union if its alternatives are.
example : StrSort.lit "2.5" ≤ .num true := by decide
example : ¬ StrSort.lit "2.50" ≤ .num false := by decide
example : StrSort.union [.lit "0", .num true] ≤ .num false := by decide
example : ¬ StrSort.union [.lit "0", .num true] ≤ .num true := by decide
-- Canonical numbers contain neither `^` nor `;`, so they may be fields of packed strings.
example : StrSort.num false ≤ .without .strPlus ['^', ';'] := by decide
example : ¬ StrSort.num false ≤ .without .str ['-'] := by decide
example : StrSort.num true ≤ .without .str ['-'] := by decide

/-! ## Unions and tuples -/

/-- info: schema of kind * -/
#guard_msgs in
#check_schema sort Key = (num | "B" | tuple ':' { t : "P", n : pos }) { [k : Key] : str }

/-- error: in the dictionary over k: the string sort (pos | "10") is not well formed: the alternatives pos and "10" of a union may admit the same string (the string "10" is a positive canonical number), and neither has a character that the other excludes -/
#guard_msgs in
#check_schema { [k : (pos | "10")] : str }

-- No canonical number begins with `1:`, but some begin with `1.`.
/-- info: schema of kind * -/
#guard_msgs in
#check_schema { [k : (num | tuple ':' { t : "1", n : str })] : str }

/-- error: in the dictionary over k: the string sort (num | tuple '.' { t : "1", n : str }) is not well formed: the alternatives num and tuple '.' { t : "1", n : str } of a union may admit the same string (some canonical numbers begin with "1."), and neither has a character that the other excludes -/
#guard_msgs in
#check_schema { [k : (num | tuple '.' { t : "1", n : str })] : str }

-- A tuple whose first field is a number is told apart by that number and the delimiter after it.
example : (StrSort.union [.lit "0", .tuple "n" (.num true) [('^', false, "x", .str)], .lit "E",
    .num true]).wf = true := by decide

/-- error: in the dictionary over k: the string sort ("5^" | tuple '^' { n : pos, x : str }) is not well formed: the alternatives "5^" and tuple '^' { n : pos, x : str } of a union may admit the same string (the string "5^" begins with a positive canonical number and '^'), and neither has a character that the other excludes -/
#guard_msgs in
#check_schema { [k : ("5^" | tuple '^' { n : pos, x : str })] : str }

-- No canonical number begins with `1:`.
/-- info: schema of kind * -/
#guard_msgs in
#check_schema { [k : (tuple '^' { n : pos, x : str } | tuple ':' { t : "1", x : str })] : str }

/-- error: in the dictionary over k: the string sort (tuple '^' { n : pos, x : str } | tuple '^' { t : "1", x : str }) is not well formed: the alternatives tuple '^' { n : pos, x : str } and tuple '^' { t : "1", x : str } of a union may admit the same string (some strings that begin with a positive canonical number and '^' begin with "1^"), and neither has a character that the other excludes -/
#guard_msgs in
#check_schema { [k : (tuple '^' { n : pos, x : str } | tuple '^' { t : "1", x : str })] : str }

/-- error: in the dictionary over k: the string sort (num | str+) is not well formed: the alternatives num and str+ of a union may admit the same string (one admits canonical numbers, and nothing is known about how the strings of the other begin), and neither has a character that the other excludes -/
#guard_msgs in
#check_schema { [k : (num | str+)] : str }

/-- error: in the dictionary over k: the string sort tuple '.' { whole : num, rest : str } is not well formed: the field whole of sort num may contain its delimiter '.', so a tuple cannot be split into its fields -/
#guard_msgs in
#check_schema { [k : tuple '.' { whole : num, rest : str }] : str }

/-! ## Node types -/

-- Field numbers beside labels: `0` is a number, but not a positive one.
/-- info: schema of kind ** -/
#guard_msgs in
#check_schema { "0" : str, "B" : { [l : str+] : str }, [n : pos] : str }

/-- error: in { "0" : str, [n : num] : str }: the key sort num of the key family over n admits the label "0", so a key of the node may belong to more than one entry -/
#guard_msgs in
#check_schema { "0" : str, [n : num] : str }

/-- error: in { [n : pos] : str, [m : num] : str }: the key sorts pos and num of the key families over n and m may admit the same string (both admit canonical numbers), so a key of the node may belong to more than one entry -/
#guard_msgs in
#check_schema { [n : pos] : str, [m : num] : str }

/-- error: in { "8.5" : str, [n : pos] : str }: the key sort pos of the key family over n admits the label "8.5", so a key of the node may belong to more than one entry -/
#guard_msgs in
#check_schema { "8.5" : str, [n : pos] : str }

/-! ## Names -/

/-- error: 'pos' is a built-in string sort, so it cannot be defined -/
#guard_msgs in
#check_schema sort pos = str+ { [k : pos] : str }

/-- error: 'num' is a built-in string sort, so it cannot be defined -/
#guard_msgs in
#check_schema type num = str in { a : num }

-- They may name variables and fields, and are not keywords of Lean.
/-- info: schema of kind ** -/
#guard_msgs in
#check_schema
  predicates P(num : num, pos : pos) end
  { num : num, pos : pos, ps : { [num : num, pos : pos] P(num, pos) : str } }

example (num pos : Nat) : num + pos = pos + num := Nat.add_comm ..

end Examples.Numbers
