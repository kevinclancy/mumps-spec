import SchemaTypes.Surface.Numbers
import SchemaTypes.Surface.Syntax

/-!
# Syntactic facts about string sorts

The rules for string sorts consult four syntactic approximations of the strings that a sort
admits:

* `StrSort.chars c ch`: whether the character `ch` may occur in a string of sort `c`. A tuple is
  well formed only if no field may contain the delimiter that follows it, so that each field ends
  at the first occurrence of its delimiter.
* `StrSort.nonempty c`: whether every string of sort `c` is nonempty, so that `c ≤ str+`.
* `StrSort.numeric pos c`: whether every string of sort `c` is a canonical number (a positive one,
  if `pos`), so that `c ≤ num` (or `c ≤ pos`).
* `StrSort.disc c`, the *discriminator* of `c`: one string that is the only string of sort `c`, or
  a prefix that every string of sort `c` begins with, or that every such string is a canonical
  number. A union is well formed only if the
  discriminators of its alternatives are pairwise disjoint, so that a string's prefix determines
  the one alternative that can admit it.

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
  | .without c cs, ch => c.chars ch && !cs.contains ch
/-- `chars`, for the later fields of a tuple and their delimiters. -/
def StrSort.charsRest : List (Char × String × StrSort) → Char → Bool
  | [], _ => false
  | (d, _, e) :: r, ch => ch == d || e.chars ch || StrSort.charsRest r ch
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
theorem StrSort.chars_tuple_cons (x y : String) (c e : StrSort) (d ch : Char)
    (r : List (Char × String × StrSort)) :
    (StrSort.tuple x c ((d, y, e) :: r)).chars ch =
      (c.chars ch || ch == d || (StrSort.tuple y e r).chars ch) := by
  simp only [StrSort.chars, StrSort.charsRest, Bool.or_assoc]

theorem StrSort.chars_tuple_nil (x : String) (c : StrSort) (ch : Char) :
    (StrSort.tuple x c []).chars ch = c.chars ch := by
  simp [StrSort.chars, StrSort.charsRest]

/-! ## Nonempty sorts -/

mutual
/-- Whether every string of sort `c` is nonempty. -/
def StrSort.nonempty : StrSort → Bool
  | .str => false
  | .strPlus => true
  | .lit s => s != ""
  | .num _ => true
  | .tuple _ c [] => c.nonempty
  | .tuple _ _ (_ :: _) => true
  | .union alts => StrSort.nonemptyAll alts
  | .without c _ => c.nonempty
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
  | .without c _ => c.numeric pos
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

/-! ## Fields of tuples

A field of a tuple is given by its *slot*: the delimiters before it, in order, and the delimiter
after it, if it is not the last (see `Atom.proj`). -/

/-- The sort of the field at the slot `before`, `after` of a tuple with first field `c` and later
fields `rest`. `none` if the tuple has no such field, or if a field that comes before the end of the
slot may contain its delimiter, so that the delimiter does not mark the end of it. In a well-formed
tuple the second never happens. -/
def StrSort.projRest (after : Option Char) :
    StrSort → List (Char × String × StrSort) → List Char → Option StrSort
  | c, [], [] => if after = none then some c else none
  | c, (δ, _, _) :: _, [] => if after = some δ ∧ c.chars δ = false then some c else none
  | c, (δ, _, e) :: r, δ' :: ds =>
    if δ' = δ ∧ c.chars δ = false then StrSort.projRest after e r ds else none
  | _, [], _ :: _ => none

mutual
/-- The sort of the field at the slot `before`, `after` of the strings of sort `c`, if they have
one: `c` is a tuple, a tuple without some characters, or a union of sorts that all have the
field. -/
def StrSort.proj (before : List Char) (after : Option Char) : StrSort → Option StrSort
  | .tuple _ c rest => StrSort.projRest after c rest before
  | .union alts => (StrSort.projAll before after alts).map .union
  | .without c cs => (c.proj before after).map (.without · cs)
  | .str | .strPlus | .lit _ | .num _ => none
/-- `proj`, for the alternatives of a union. -/
def StrSort.projAll (before : List Char) (after : Option Char) :
    List StrSort → Option (List StrSort)
  | [] => some []
  | a :: r =>
    match a.proj before after, StrSort.projAll before after r with
    | some b, some bs => some (b :: bs)
    | _, _ => none
end

theorem StrSort.projAll_mem {before : List Char} {after : Option Char} :
    ∀ {alts bs : List StrSort} {a : StrSort}, StrSort.projAll before after alts = some bs →
    a ∈ alts → ∃ b ∈ bs, a.proj before after = some b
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
abbrev Slot := String × List Char × Option Char

/-- The slots of a tuple, whose first field `x` comes after the delimiters `before`. -/
def StrSort.slotsRest (before : List Char) (x : String) :
    List (Char × String × StrSort) → List Slot
  | [] => [(x, before, none)]
  | (δ, y, _) :: r => (x, before, some δ) :: StrSort.slotsRest (before ++ [δ]) y r

mutual
/-- The named fields of the strings of sort `c`. A union has the fields that all of its alternatives
have, at the same slot and with the same name. Only the elaborator and the printer use the names. -/
def StrSort.slots : StrSort → List Slot
  | .tuple x _ rest => StrSort.slotsRest [] x rest
  | .union alts => (StrSort.slotsAll alts).getD []
  | .without c _ => c.slots
  | .str | .strPlus | .lit _ | .num _ => []
/-- The fields common to the alternatives of a union, if it has any alternatives. -/
def StrSort.slotsAll : List StrSort → Option (List Slot)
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
  | .without c _ => c.size + 1
def StrSort.sizeRest : List (Char × String × StrSort) → Nat
  | [] => 0
  | (_, _, e) :: r => e.size + StrSort.sizeRest r + 1
def StrSort.sizeAll : List StrSort → Nat
  | [] => 0
  | a :: r => a.size + StrSort.sizeAll r
end

theorem StrSort.size_pos : ∀ c : StrSort, 0 < c.size
  | .str | .strPlus | .lit _ | .num _ => by simp [StrSort.size]
  | .tuple .. | .union _ | .without .. => by simp [StrSort.size]

theorem StrSort.size_le_sizeAll : ∀ {alts : List StrSort} {a : StrSort}, a ∈ alts →
    a.size ≤ StrSort.sizeAll alts
  | b :: r, a, h => by
    simp only [StrSort.sizeAll]
    cases h with
    | head => omega
    | tail _ h => have := size_le_sizeAll h; omega

theorem StrSort.size_tuple_cons (x y : String) (c e : StrSort) (d : Char)
    (r : List (Char × String × StrSort)) :
    (StrSort.tuple x c ((d, y, e) :: r)).size = c.size + (StrSort.tuple y e r).size + 1 := by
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
includes the delimiter that follows it, and so on; the discriminator of a union is the longest
common prefix of the discriminators of its alternatives. -/
def StrSort.disc : StrSort → Disc
  | .str | .strPlus => .startsWith []
  | .lit s => .exact s.toList
  | .num pos => .numeric pos
  | .tuple _ c rest => StrSort.discRest rest c.disc
  | .union alts => .startsWith ((StrSort.discAny alts).getD [])
  | .without c _ => c.disc
/-- `disc`, for a tuple whose first field has discriminator `D`, followed by `rest`. -/
def StrSort.discRest : List (Char × String × StrSort) → Disc → Disc
  | [], D => D
  | (d, _, e) :: r, D => D.cat d (StrSort.discRest r e.disc)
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
    (r : List (Char × String × StrSort)) :
    (StrSort.tuple x c ((d, y, e) :: r)).disc = c.disc.cat d (StrSort.tuple y e r).disc := by
  simp [StrSort.disc, StrSort.discRest]

/-- Whether the discriminators of a list of sorts are pairwise disjoint. -/
def StrSort.allDisjoint : List StrSort → Bool
  | [] => true
  | a :: r => r.all (fun b => a.disc.disjoint b.disc) && StrSort.allDisjoint r

theorem StrSort.allDisjoint_iff : ∀ {alts : List StrSort},
    StrSort.allDisjoint alts = true ↔ alts.Pairwise (fun a b => a.disc.disjoint b.disc = true)
  | [] => by simp [StrSort.allDisjoint]
  | a :: r => by simp [StrSort.allDisjoint, allDisjoint_iff (alts := r)]

/-! ## Alternatives -/

/-- The sorts of the alternatives of `c`: those of a union, and otherwise only `c` itself. -/
def StrSort.alternatives : StrSort → List StrSort
  | .union alts => alts
  | .without c cs => c.alternatives.map (.without · cs)
  | c => [c]

/-- The strings of `c` and `d` are told apart by the prefixes of their alternatives. This tells more
sorts apart than their own discriminators do, because the discriminator of a union is only the
longest common prefix of its alternatives. -/
def StrSort.separate (c d : StrSort) : Bool :=
  c.alternatives.all fun a => d.alternatives.all fun b => a.disc.disjoint b.disc

end SchemaTypes.Surface
