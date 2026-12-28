import SchemaTypes.Surface.Numbers
import SchemaTypes.Surface.Syntax

/-!
# Syntactic facts about string sorts

The rules for string sorts consult syntactic approximations of the strings that a sort admits:

* `StrSort.chars c ch`: whether the character `ch` may occur in a string of sort `c`. A tuple is
  well formed only if no field may contain the delimiter that follows it, so that each field ends
  at the first occurrence of its delimiter.
* `StrSort.nonempty c`: whether every string of sort `c` is nonempty, so that `c ≤ str+`.
* `StrSort.empty c`: whether the empty string has the sort `c`, so that a field of the sort `c` may be
  optional.
* `StrSort.numeric pos c`: whether every string of sort `c` is a canonical number (a positive one,
  if `pos`), so that `c ≤ num` (or `c ≤ pos`).
* `StrSort.charList c`: the characters that may occur in a string of sort `c`, if they are finitely
  many, so that `c ≤ (d from 'δ₁', …)` can be decided.
* `StrSort.first c ch`: whether a string of sort `c` may begin with `ch`. What follows the number of
  a `tuple +` may not begin with a character that could continue the number.
* `StrSort.must c`: characters that occur in every string of sort `c`.
* `StrSort.disc c`, the *discriminator* of `c`: one string that is the only string of sort `c`, or
  a prefix that every string of sort `c` begins with, or that every such string is a canonical
  number.

A union is well formed only if its alternatives are pairwise *apart* (`StrSort.apart`), so that at
most one of them admits a string. Two sorts are apart if their discriminators are disjoint, or if
one always contains a character that the other never contains, as with the MUMPS test `s["P"`, or if
no character can begin a string of both.

`SchemaTypes.Semantics.Sorts` proves that each approximation is sound. This file also finds the
fields of a tuple (`StrSort.proj` and `StrSort.slots`).

All functions here are structurally recursive, so that the kernel can evaluate them. A sort is a
nested inductive type, so each function comes with helpers for the lists of fields and
alternatives, and a `simp` lemma that states the helper with `List.any` or `List.all`.
-/

namespace SchemaTypes.Surface

/-! ## Characters -/

mutual
/-- Whether the character `ch` may occur in a string of sort `c` (an over-approximation). -/
def StrSort.chars : StrSort → Char → Bool
  | .str, _ | .strPlus, _ => true
  | .lit s, ch => s.toList.contains ch
  | .num pos, ch => isNumChar pos ch
  | .tuple _ c rest, ch => c.chars ch || StrSort.charsRest rest ch
  | .union alts, ch => StrSort.charsAny alts ch
  | .numTuple _ pos _ e, ch => isNumChar pos ch || e.chars ch
  | .without c cs, ch => c.chars ch && !cs.contains ch
  | .only c cs, ch => c.chars ch && cs.contains ch
/-- `chars`, for the later fields of a tuple and their delimiters. -/
def StrSort.charsRest : List (Char × Bool × String × StrSort) → Char → Bool
  | [], _ => false
  | (d, _, _, e) :: r, ch => ch == d || e.chars ch || StrSort.charsRest r ch
/-- `chars`, for the alternatives of a union. -/
def StrSort.charsAny : List StrSort → Char → Bool
  | [], _ => false
  | a :: r, ch => a.chars ch || StrSort.charsAny r ch
end

@[simp] theorem StrSort.charsAny_eq (alts : List StrSort) (ch : Char) :
    StrSort.charsAny alts ch = alts.any (·.chars ch) := by
  induction alts with
  | nil => rfl
  | cons a r ih => simp [StrSort.charsAny, ih]

/-- The characters of a tuple whose first field is followed by more fields. -/
theorem StrSort.chars_tuple_cons (x y : String) (c e : StrSort) (d ch : Char) (o : Bool)
    (r : List (Char × Bool × String × StrSort)) :
    (StrSort.tuple x c ((d, o, y, e) :: r)).chars ch =
      (c.chars ch || ch == d || (StrSort.tuple y e r).chars ch) := by
  simp only [StrSort.chars, StrSort.charsRest, Bool.or_assoc]

theorem StrSort.chars_tuple_nil (x : String) (c : StrSort) (ch : Char) :
    (StrSort.tuple x c []).chars ch = c.chars ch := by
  simp [StrSort.chars, StrSort.charsRest]

/-- The elements of two lists, if both are given. -/
def appendAll : Option (List Char) → Option (List Char) → Option (List Char)
  | some l, some m => some (l ++ m)
  | _, _ => none

theorem appendAll_eq_some {a b : Option (List Char)} {l : List Char} :
    appendAll a b = some l ↔ ∃ l₁ l₂, a = some l₁ ∧ b = some l₂ ∧ l = l₁ ++ l₂ := by
  cases a <;> cases b <;> simp [appendAll, eq_comm]

mutual
/-- The characters that may occur in a string of sort `c`, or `none` if they are not known to be
finitely many. -/
def StrSort.charList : StrSort → Option (List Char)
  | .str | .strPlus => none
  | .lit s => some s.toList
  | .num pos => some (numChars pos)
  | .tuple _ c rest => appendAll c.charList (StrSort.charListRest rest)
  | .numTuple _ pos _ e => appendAll (some (numChars pos)) e.charList
  | .union alts => StrSort.charListAny alts
  | .without c cs => c.charList.map (·.filter (!cs.contains ·))
  | .only c cs => some (cs.filter c.chars)
/-- `charList`, for the later fields of a tuple and their delimiters. -/
def StrSort.charListRest : List (Char × Bool × String × StrSort) → Option (List Char)
  | [] => some []
  | (d, _, _, e) :: r => appendAll (some [d]) (appendAll e.charList (StrSort.charListRest r))
/-- `charList`, for the alternatives of a union. -/
def StrSort.charListAny : List StrSort → Option (List Char)
  | [] => some []
  | a :: r => appendAll a.charList (StrSort.charListAny r)
end

mutual
/-- `charList` lists the same characters as `chars`. -/
theorem StrSort.mem_charList {ch : Char} : ∀ {c : StrSort} {l : List Char}, c.charList = some l →
    (ch ∈ l ↔ c.chars ch = true)
  | .str, _, h | .strPlus, _, h => by simp [StrSort.charList] at h
  | .lit s, l, h => by
    simp only [StrSort.charList, Option.some.injEq] at h; subst h; simp [StrSort.chars]
  | .num pos, l, h => by
    simp only [StrSort.charList, Option.some.injEq] at h; subst h; exact mem_numChars
  | .tuple _ c rest, l, h => by
    simp only [StrSort.charList, appendAll_eq_some] at h
    obtain ⟨l₁, l₂, h₁, h₂, rfl⟩ := h
    simp [StrSort.chars, StrSort.mem_charList h₁, StrSort.mem_charListRest h₂]
  | .numTuple _ pos _ e, l, h => by
    simp only [StrSort.charList, appendAll_eq_some, Option.some.injEq] at h
    obtain ⟨l₁, l₂, rfl, h₂, rfl⟩ := h
    simp [StrSort.chars, StrSort.mem_charList h₂, mem_numChars]
  | .union alts, l, h => StrSort.mem_charListAny (alts := alts) h
  | .without c cs, l, h => by
    simp only [StrSort.charList, Option.map_eq_some_iff] at h
    obtain ⟨l₁, h₁, rfl⟩ := h
    simp [StrSort.chars, StrSort.mem_charList h₁]
  | .only c cs, l, h => by
    simp only [StrSort.charList, Option.some.injEq] at h; subst h
    simp [StrSort.chars, and_comm]
theorem StrSort.mem_charListRest {ch : Char} : ∀ {rest : List (Char × Bool × String × StrSort)}
    {l : List Char}, StrSort.charListRest rest = some l →
    (ch ∈ l ↔ StrSort.charsRest rest ch = true)
  | [], l, h => by simp only [StrSort.charListRest, Option.some.injEq] at h; subst h
                   simp [StrSort.charsRest]
  | (d, _, _, e) :: r, l, h => by
    simp only [StrSort.charListRest, appendAll_eq_some, Option.some.injEq] at h
    obtain ⟨_, _, rfl, ⟨l₁, l₂, h₁, h₂, rfl⟩, rfl⟩ := h
    simp [StrSort.charsRest, StrSort.mem_charList h₁, StrSort.mem_charListRest h₂, or_assoc]
theorem StrSort.mem_charListAny {ch : Char} : ∀ {alts : List StrSort} {l : List Char},
    StrSort.charListAny alts = some l → (ch ∈ l ↔ StrSort.charsAny alts ch = true)
  | [], l, h => by simp only [StrSort.charListAny, Option.some.injEq] at h; subst h
                   simp [StrSort.charsAny]
  | a :: r, l, h => by
    simp only [StrSort.charListAny, appendAll_eq_some] at h
    obtain ⟨l₁, l₂, h₁, h₂, rfl⟩ := h
    simp [StrSort.charsAny, StrSort.mem_charList h₁, StrSort.mem_charListAny h₂]
end

/-- Whether only the characters `cs` can occur in a string of sort `c`. -/
def StrSort.within (cs : List Char) (c : StrSort) : Bool :=
  match c.charList with
  | some l => l.all cs.contains
  | none => false

theorem StrSort.within_iff {cs : List Char} {c : StrSort} :
    c.within cs = true ↔ c.charList.isSome = true ∧ ∀ ch, c.chars ch = true → ch ∈ cs := by
  unfold StrSort.within
  split
  · next l h => simp [h, ← StrSort.mem_charList h]
  · next h => simp [h]

/-! ## Nonempty sorts -/

mutual
/-- Whether every string of sort `c` is nonempty. -/
def StrSort.nonempty : StrSort → Bool
  | .str => false
  | .strPlus => true
  | .lit s => s != ""
  | .num _ => true
  | .tuple _ c [] => c.nonempty
  | .tuple _ c ((_, o, _) :: _) => !o || c.nonempty
  | .union alts => StrSort.nonemptyAll alts
  | .numTuple .. => true
  | .without c _ | .only c _ => c.nonempty
/-- `nonempty`, for the alternatives of a union. -/
def StrSort.nonemptyAll : List StrSort → Bool
  | [] => true
  | a :: r => a.nonempty && StrSort.nonemptyAll r
end

@[simp] theorem StrSort.nonemptyAll_eq (alts : List StrSort) :
    StrSort.nonemptyAll alts = alts.all (·.nonempty) := by
  induction alts with
  | nil => rfl
  | cons a r ih => simp [StrSort.nonemptyAll, ih]

mutual
/-- Whether the empty string has the sort `c`. An optional field must have such a sort, because it
reads as the empty string when it is absent. -/
def StrSort.empty : StrSort → Bool
  | .str => true
  | .strPlus | .num _ | .numTuple .. => false
  | .lit s => s == ""
  | .tuple _ c [] => c.empty
  | .tuple _ c ((_, o, _) :: _) => o && c.empty
  | .union alts => StrSort.emptyAny alts
  | .without c _ | .only c _ => c.empty
/-- `empty`, for the alternatives of a union. -/
def StrSort.emptyAny : List StrSort → Bool
  | [] => false
  | a :: r => a.empty || StrSort.emptyAny r
end

mutual
/-- Whether a tuple in `c` has an optional field, so that two strings of `c` may have the same fields:
`a^b` and `a^b^`, if the last field is optional. -/
def StrSort.hasOptional : StrSort → Bool
  | .str | .strPlus | .lit _ | .num _ => false
  | .tuple _ c rest => c.hasOptional || StrSort.hasOptionalRest rest
  | .union alts => StrSort.hasOptionalAny alts
  | .numTuple _ _ _ c | .without c _ | .only c _ => c.hasOptional
/-- `hasOptional`, for the later fields of a tuple. -/
def StrSort.hasOptionalRest : List (Char × Bool × String × StrSort) → Bool
  | [] => false
  | (_, o, _, e) :: r => o || e.hasOptional || StrSort.hasOptionalRest r
/-- `hasOptional`, for the alternatives of a union. -/
def StrSort.hasOptionalAny : List StrSort → Bool
  | [] => false
  | a :: r => a.hasOptional || StrSort.hasOptionalAny r
end

/-- Whether the fields after an optional delimiter (`o`), the first of which has the sort `e`, may
all be absent: they are optional, and the empty string has their sorts. -/
def StrSort.mayStop (o : Bool) (e : StrSort) (r : List (Char × Bool × String × StrSort)) : Bool :=
  !o || (e.empty && r.all fun f => f.2.1 && f.2.2.2.empty)

/-! ## Numeric sorts -/

mutual
/-- Whether every string of sort `c` is a canonical number; a positive one, if `pos`. -/
def StrSort.numeric (pos : Bool) : StrSort → Bool
  | .str | .strPlus => false
  | .lit s => isCanon pos s.toList
  | .num pos' => !pos || pos'
  | .tuple _ c [] => c.numeric pos
  | .tuple _ _ (_ :: _) => false
  | .union alts => StrSort.numericAll pos alts
  | .numTuple .. => false
  | .without c _ | .only c _ => c.numeric pos
/-- `numeric`, for the alternatives of a union. -/
def StrSort.numericAll (pos : Bool) : List StrSort → Bool
  | [] => true
  | a :: r => a.numeric pos && StrSort.numericAll pos r
end

@[simp] theorem StrSort.numericAll_eq (pos : Bool) (alts : List StrSort) :
    StrSort.numericAll pos alts = alts.all (·.numeric pos) := by
  induction alts with
  | nil => rfl
  | cons a r ih => simp [StrSort.numericAll, ih]

/-! ## First characters -/

mutual
/-- Whether a string of sort `c` may begin with the character `ch` (an over-approximation). -/
def StrSort.first : StrSort → Char → Bool
  | .str, _ | .strPlus, _ => true
  | .lit s, ch => s.toList.head? == some ch
  | .num pos, ch | .numTuple _ pos _ _, ch => isCanonPrefix pos [ch]
  | .tuple _ c [], ch => c.first ch
  | .tuple _ c ((d, _, _) :: _), ch => c.first ch || (!c.nonempty && ch == d)
  | .union alts, ch => StrSort.firstAny alts ch
  | .without c cs, ch => c.first ch && !cs.contains ch
  | .only c cs, ch => c.first ch && cs.contains ch
/-- `first`, for the alternatives of a union. -/
def StrSort.firstAny : List StrSort → Char → Bool
  | [], _ => false
  | a :: r, ch => a.first ch || StrSort.firstAny r ch
end

@[simp] theorem StrSort.firstAny_eq (alts : List StrSort) (ch : Char) :
    StrSort.firstAny alts ch = alts.any (·.first ch) := by
  induction alts with
  | nil => rfl
  | cons a r ih => simp [StrSort.firstAny, ih]

mutual
/-- Characters among which are all those that a string of sort `c` may begin with, or `none` if they
are not known to be finitely many. -/
def StrSort.firstList : StrSort → Option (List Char)
  | .str | .strPlus => none
  | .lit s => some (s.toList.take 1)
  | .num pos | .numTuple _ pos _ _ => some (numChars pos)
  | .tuple _ c [] => c.firstList
  | .tuple _ c ((d, _, _) :: _) => c.firstList.map (d :: ·)
  | .union alts => StrSort.firstListAny alts
  | .without c _ => c.firstList
  | .only _ cs => some cs
/-- `firstList`, for the alternatives of a union. -/
def StrSort.firstListAny : List StrSort → Option (List Char)
  | [] => some []
  | a :: r => appendAll a.firstList (StrSort.firstListAny r)
end

mutual
/-- `firstList` contains every character that `first` allows. -/
theorem StrSort.mem_firstList {ch : Char} : ∀ {c : StrSort} {l : List Char},
    c.firstList = some l → c.first ch = true → ch ∈ l
  | .str, _, h, _ | .strPlus, _, h, _ => by simp [StrSort.firstList] at h
  | .lit s, l, h, hf => by
    simp only [StrSort.firstList, Option.some.injEq] at h; subst h
    simp only [StrSort.first, beq_iff_eq] at hf
    cases hs : s.toList with
    | nil => simp [hs] at hf
    | cons a r => simp [hs] at hf; simp [hf]
  | .num pos, l, h, hf | .numTuple _ pos _ _, l, h, hf => by
    simp only [StrSort.firstList, Option.some.injEq] at h; subst h
    obtain ⟨t, ht⟩ := isCanonPrefix_iff.mp hf
    exact mem_numChars.mpr (isCanon_chars ht ch (by simp))
  | .tuple _ c [], l, h, hf => StrSort.mem_firstList (c := c) h hf
  | .tuple _ c ((d, _, _) :: _), l, h, hf => by
    simp only [StrSort.firstList, Option.map_eq_some_iff] at h
    obtain ⟨l', h', rfl⟩ := h
    simp only [StrSort.first, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hf
    rcases hf with hf | ⟨-, rfl⟩
    · exact List.mem_cons_of_mem _ (StrSort.mem_firstList h' hf)
    · exact List.mem_cons_self
  | .union alts, l, h, hf => StrSort.mem_firstListAny (alts := alts) h hf
  | .without c _, l, h, hf => by
    simp only [StrSort.first, Bool.and_eq_true] at hf
    exact StrSort.mem_firstList (c := c) h hf.1
  | .only c cs, l, h, hf => by
    simp only [StrSort.firstList, Option.some.injEq] at h; subst h
    simp only [StrSort.first, Bool.and_eq_true] at hf
    simpa using hf.2
/-- `mem_firstList`, for the alternatives of a union. -/
theorem StrSort.mem_firstListAny {ch : Char} : ∀ {alts : List StrSort} {l : List Char},
    StrSort.firstListAny alts = some l → StrSort.firstAny alts ch = true → ch ∈ l
  | [], _, _, hf => by simp [StrSort.firstAny] at hf
  | a :: r, l, h, hf => by
    simp only [StrSort.firstListAny, appendAll_eq_some] at h
    obtain ⟨l₁, l₂, h₁, h₂, rfl⟩ := h
    simp only [StrSort.firstAny, Bool.or_eq_true] at hf
    rcases hf with hf | hf
    · exact List.mem_append_left _ (StrSort.mem_firstList h₁ hf)
    · exact List.mem_append_right _ (StrSort.mem_firstListAny h₂ hf)
end

/-- The characters that could continue a number: digits, a point, and `E`, which begins an exponent
in MUMPS. -/
def numContinue : List Char := ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '.', 'E']

/-- Whether a number followed by a string of sort `c` ends where a unary `+` stops reading: no string
of sort `c` begins with a character that could continue the number. -/
def StrSort.endsNum (c : StrSort) : Bool := numContinue.all fun ch => !c.first ch

/-! ## Characters that always occur -/

mutual
/-- Characters that occur in every string of sort `c`. -/
def StrSort.must : StrSort → List Char
  | .str | .strPlus | .num _ => []
  | .lit s => s.toList
  | .tuple _ c rest => c.must ++ StrSort.mustRest rest
  | .numTuple _ _ _ e => e.must
  | .union alts => StrSort.mustAll alts
  | .without c _ | .only c _ => c.must
/-- `must`, for the later fields of a tuple and their delimiters. Nothing after an optional delimiter
need occur. -/
def StrSort.mustRest : List (Char × Bool × String × StrSort) → List Char
  | [] => []
  | (d, o, _, e) :: r => if o then [] else d :: (e.must ++ StrSort.mustRest r)
/-- `must`, for a union: the characters that occur in every string of each alternative. -/
def StrSort.mustAll : List StrSort → List Char
  | [] => []
  | [a] => a.must
  | a :: b :: r => a.must.filter (StrSort.mustAll (b :: r)).contains
end

/-! ## Fields of tuples

A field of a tuple is given by its slot (`Slot`): the delimiters before it, in order, and the
delimiter after it, if it is not the last; or, in a `tuple +`, the number or what follows it. -/

/-- The sort of the field at the slot `before`, `after` of a tuple with first field `c` and later
fields `rest`. `none` if the tuple has no such field, or if a field that comes before the end of the
slot may contain its delimiter, so that the delimiter does not mark the end of it, or if the field may
be absent although the empty string does not have its sort. In a well-formed tuple only the first
happens. -/
def StrSort.projRest (after : Option Char) :
    StrSort → List (Char × Bool × String × StrSort) → List Char → Option StrSort
  | c, [], [] => if after = none then some c else none
  | c, (δ, _, _) :: _, [] => if after = some δ ∧ c.chars δ = false then some c else none
  | c, (δ, o, _, e) :: r, δ' :: ds =>
    if δ' = δ ∧ c.chars δ = false then
      (StrSort.projRest after e r ds).filter fun d => !o || d.empty
    else none
  | _, [], _ :: _ => none

/-- The sort of the field at the slot `s` of a `tuple +`: of the number, or of what follows it. -/
def StrSort.projNum (pos : Bool) (e : StrSort) : Slot → Option StrSort
  | .num => if e.endsNum then some (.num pos) else none
  | .rest => if e.endsNum then some e else none
  | .piece _ _ => none

mutual
/-- The sort of the field at the slot `s` of the strings of sort `c`, if they have one: `c` is a
tuple, a tuple restricted to some characters, or a union of sorts that all have the field. -/
def StrSort.proj (s : Slot) : StrSort → Option StrSort
  | .tuple _ c rest =>
    match s with
    | .piece before after => StrSort.projRest after c rest before
    | .num | .rest => none
  | .numTuple _ pos _ e => StrSort.projNum pos e s
  | .union alts => (StrSort.projAll s alts).map .union
  | .without c cs => (c.proj s).map (.without · cs)
  | .only c cs => (c.proj s).map (.only · cs)
  | .str | .strPlus | .lit _ | .num _ => none
/-- `proj`, for the alternatives of a union. -/
def StrSort.projAll (s : Slot) : List StrSort → Option (List StrSort)
  | [] => some []
  | a :: r =>
    match a.proj s, StrSort.projAll s r with
    | some b, some bs => some (b :: bs)
    | _, _ => none
end

theorem StrSort.projAll_mem {s : Slot} :
    ∀ {alts bs : List StrSort} {a : StrSort}, StrSort.projAll s alts = some bs →
    a ∈ alts → ∃ b ∈ bs, a.proj s = some b
  | [], _, _, _, h => by cases h
  | a :: r, bs, a', h, hm => by
    simp only [StrSort.projAll] at h
    split at h
    · rename_i b bs' hb hbs
      simp only [Option.some.injEq] at h; subst h
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨b, List.mem_cons_self .., hb⟩
      · obtain ⟨b', hb', h'⟩ := StrSort.projAll_mem hbs hm
        exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩
    · simp at h

/-- A slot with the name of its field. -/
abbrev NamedSlot := String × Slot

/-- The slots of a tuple, whose first field `x` comes after the delimiters `before`. -/
def StrSort.slotsRest (before : List Char) (x : String) :
    List (Char × Bool × String × StrSort) → List NamedSlot
  | [] => [(x, .piece before none)]
  | (δ, _, y, _) :: r => (x, .piece before (some δ)) :: StrSort.slotsRest (before ++ [δ]) y r

mutual
/-- The named fields of the strings of sort `c`. A union has the fields that all of its alternatives
have, at the same slot and with the same name. Only the elaborator and the printer use the names. -/
def StrSort.slots : StrSort → List NamedSlot
  | .tuple x _ rest => StrSort.slotsRest [] x rest
  | .union alts => (StrSort.slotsAll alts).getD []
  | .numTuple x _ y _ => [(x, .num), (y, .rest)]
  | .without c _ | .only c _ => c.slots
  | .str | .strPlus | .lit _ | .num _ => []
/-- The fields common to the alternatives of a union, if it has any alternatives. -/
def StrSort.slotsAll : List StrSort → Option (List NamedSlot)
  | [] => none
  | a :: r => some <| match StrSort.slotsAll r with
    | none => a.slots
    | some ss => a.slots.filter ss.contains
end

/-! ## Size

The checker decides subsorting by recursion on a bound on the size of the two sorts
(`StrSort.leN`), because its rules recurse into either sort, or into both. -/

mutual
/-- The number of constructors in a sort, counting each field of a tuple. -/
def StrSort.size : StrSort → Nat
  | .str | .strPlus | .lit _ | .num _ => 1
  | .tuple _ c rest => c.size + StrSort.sizeRest rest + 1
  | .union alts => StrSort.sizeAll alts + 1
  | .numTuple _ _ _ c | .without c _ | .only c _ => c.size + 1
def StrSort.sizeRest : List (Char × Bool × String × StrSort) → Nat
  | [] => 0
  | (_, _, _, e) :: r => e.size + StrSort.sizeRest r + 1
def StrSort.sizeAll : List StrSort → Nat
  | [] => 0
  | a :: r => a.size + StrSort.sizeAll r
end

theorem StrSort.size_pos : ∀ c : StrSort, 0 < c.size
  | .str | .strPlus | .lit _ | .num _ => by simp [StrSort.size]
  | .tuple .. | .numTuple .. | .union _ | .without .. | .only .. => by simp [StrSort.size]

theorem StrSort.size_le_sizeAll : ∀ {alts : List StrSort} {a : StrSort}, a ∈ alts →
    a.size ≤ StrSort.sizeAll alts
  | b :: r, a, h => by
    simp only [StrSort.sizeAll]
    cases h with
    | head => omega
    | tail _ h => have := size_le_sizeAll h; omega

theorem StrSort.size_tuple_cons (x y : String) (c e : StrSort) (d : Char) (o : Bool)
    (r : List (Char × Bool × String × StrSort)) :
    (StrSort.tuple x c ((d, o, y, e) :: r)).size = c.size + (StrSort.tuple y e r).size + 1 := by
  simp only [StrSort.size, StrSort.sizeRest]

/-! ## Discriminators -/

/-- A discriminator: what is known about every string of a sort, mostly about its beginning. -/
inductive Disc where
  /-- The sort admits at most the one string `s`. -/
  | exact (s : List Char)
  /-- Every string of the sort begins with `p`. -/
  | startsWith (p : List Char)
  /-- Every string of the sort is a canonical number; a positive one, if `pos`. -/
  | numeric (pos : Bool)
  /-- Every string of the sort is such a number followed by `d` and any other characters. -/
  | numericThen (pos : Bool) (d : Char)
  deriving DecidableEq, Repr, Inhabited

/-- The known beginning of the strings. -/
def Disc.str : Disc → List Char
  | .exact s | .startsWith s => s
  | .numeric _ | .numericThen _ _ => []

/-- The discriminator of the strings `s ++ t`, where `t` has discriminator `D`. Of a number `t`
that follows other characters, only those characters are remembered. -/
def Disc.prepend (s : List Char) : Disc → Disc
  | .exact t => .exact (s ++ t)
  | .startsWith p => .startsWith (s ++ p)
  | .numeric _ | .numericThen _ _ => .startsWith s

/-- The discriminator of the strings `s ++ d :: t`, where `s` has discriminator `D` and `t` has
discriminator `E`. -/
def Disc.cat : Disc → Char → Disc → Disc
  | .exact s, d, E => E.prepend (s ++ [d])
  | .startsWith p, _, _ => .startsWith p
  | .numeric pos, d, _ => .numericThen pos d
  | .numericThen pos d, _, _ => .numericThen pos d

/-- Whether `l` begins with a canonical number followed by `d`. -/
def beginsCanonThen (pos : Bool) (d : Char) (l : List Char) : Bool :=
  (List.range l.length).any fun i => isCanon pos (l.take i) && l[i]? == some d

/-- Whether no string can have both discriminators. A string is not a number if it is not a
canonical number, and a string that begins with `p` is not a number if no canonical number begins
with `p` (`isCanonPrefix`). A string that begins with `p` does not begin with a number and `d` if
`p` does not, and no canonical number begins with `p`. -/
def Disc.disjoint : Disc → Disc → Bool
  | .exact s, .exact t => s != t
  | .exact s, .startsWith p | .startsWith p, .exact s => !p.isPrefixOf s
  | .startsWith p, .startsWith q => !p.isPrefixOf q && !q.isPrefixOf p
  | .numeric pos, .exact s | .exact s, .numeric pos => !isCanon pos s
  | .numeric pos, .startsWith p | .startsWith p, .numeric pos => !isCanonPrefix pos p
  | .numeric _, .numeric _ => false
  | .numericThen pos d, .exact s | .exact s, .numericThen pos d => !beginsCanonThen pos d s
  | .numericThen pos d, .startsWith p | .startsWith p, .numericThen pos d =>
    !beginsCanonThen pos d p && !isCanonPrefix pos p
  | .numericThen _ d, .numeric pos | .numeric pos, .numericThen _ d => !isNumChar pos d
  | .numericThen _ _, .numericThen _ _ => false

/-- The longest common prefix of two lists. -/
def lcp : List Char → List Char → List Char
  | a :: as, b :: bs => if a = b then a :: lcp as bs else []
  | _, _ => []

mutual
/-- The discriminator of a sort. The discriminator of a tuple whose first field is a literal
includes the delimiter that follows it, unless a string may stop there, and so on; the discriminator of a union is the longest
common prefix of the discriminators of its alternatives. -/
def StrSort.disc : StrSort → Disc
  | .str | .strPlus => .startsWith []
  | .lit s => .exact s.toList
  | .num pos => .numeric pos
  | .tuple _ c rest => StrSort.discRest rest c.disc
  | .union alts => .startsWith ((StrSort.discAny alts).getD [])
  | .numTuple .. => .startsWith []
  | .without c _ | .only c _ => c.disc
/-- `disc`, for a tuple whose first field has discriminator `D`, followed by `rest`. -/
def StrSort.discRest : List (Char × Bool × String × StrSort) → Disc → Disc
  | [], D => D
  | (d, o, _, e) :: r, D =>
    if o then .startsWith D.str else D.cat d (StrSort.discRest r e.disc)
/-- The longest common prefix of the discriminators of a union's alternatives, if it has any. -/
def StrSort.discAny : List StrSort → Option (List Char)
  | [] => none
  | a :: r => some <| match StrSort.discAny r with
    | none => a.disc.str
    | some p => lcp a.disc.str p
end

theorem StrSort.disc_tuple_nil (x : String) (c : StrSort) :
    (StrSort.tuple x c []).disc = c.disc := by
  simp [StrSort.disc, StrSort.discRest]

theorem StrSort.disc_tuple_cons (x y : String) (c e : StrSort) (d : Char)
    (r : List (Char × Bool × String × StrSort)) :
    (StrSort.tuple x c ((d, false, y, e) :: r)).disc = c.disc.cat d (StrSort.tuple y e r).disc := by
  simp [StrSort.disc, StrSort.discRest]

theorem StrSort.disc_tuple_opt (x y : String) (c e : StrSort) (d : Char)
    (r : List (Char × Bool × String × StrSort)) :
    (StrSort.tuple x c ((d, true, y, e) :: r)).disc = .startsWith c.disc.str := by
  simp [StrSort.disc, StrSort.discRest]

/-! ## Sorts that are apart -/

/-- Every string of `c` contains a character that no string of `d` contains. In MUMPS, a program
tells such sorts apart with the operator "contains", as in `s["P"`. -/
def StrSort.apartByChar (c d : StrSort) : Bool := c.must.any fun ch => !d.chars ch

/-- No string of `d` begins as the strings of `c` do, which are nonempty and begin with one of
finitely many characters. -/
def StrSort.apartByFirst (c d : StrSort) : Bool :=
  c.nonempty && match c.firstList with
    | some l => l.all fun ch => !(c.first ch && d.first ch)
    | none => false

/-- Whether `c` and `d` are told apart, so that no string belongs to both: by their discriminators,
by a character that one always contains and the other never does, or by their first characters. -/
def StrSort.apart (c d : StrSort) : Bool :=
  c.disc.disjoint d.disc || c.apartByChar d || d.apartByChar c || c.apartByFirst d ||
    d.apartByFirst c

/-- Whether the sorts of a list are pairwise apart. -/
def StrSort.allApart : List StrSort → Bool
  | [] => true
  | a :: r => r.all (fun b => a.apart b) && StrSort.allApart r

theorem StrSort.allApart_iff : ∀ {alts : List StrSort},
    StrSort.allApart alts = true ↔ alts.Pairwise (fun a b => a.apart b = true)
  | [] => by simp [StrSort.allApart]
  | a :: r => by simp [StrSort.allApart, allApart_iff (alts := r)]

/-! ## Alternatives -/

/-- The sorts of the alternatives of `c`: those of a union, and otherwise only `c` itself. -/
def StrSort.alternatives : StrSort → List StrSort
  | .union alts => alts
  | .without c cs => c.alternatives.map (.without · cs)
  | .only c cs => c.alternatives.map (.only · cs)
  | c => [c]

/-- Each alternative of `c` is apart from each alternative of `d`. This tells more sorts apart than
`apart` does on the unions themselves, because the discriminator of a union is only the longest common
prefix of its alternatives. -/
def StrSort.separate (c d : StrSort) : Bool :=
  c.alternatives.all fun a => d.alternatives.all fun b => a.apart b

end SchemaTypes.Surface
