import SchemaTypes.Surface.Syntax

/-!
# Syntactic facts about string sorts

The rules for tuple and union sorts (`StrSort.tuple`, `StrSort.union`) consult three syntactic
approximations of the strings that a sort admits:

* `StrSort.chars c ch`: whether the character `ch` may occur in a string of sort `c`. A tuple is
  well formed only if no field may contain the delimiter that follows it, so that each field ends
  at the first occurrence of its delimiter.
* `StrSort.nonempty c`: whether every string of sort `c` is nonempty, so that `c ≤ str+`.
* `StrSort.disc c`, the *discriminator* of `c`: either one string that is the only string of sort
  `c`, or a prefix that every string of sort `c` begins with. A union is well formed only if the
  discriminators of its alternatives are pairwise disjoint, so that a string's prefix determines
  the one alternative that can admit it.

`SchemaTypes.Semantics.Sorts` proves that each approximation is sound.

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

/-! ## Size

The checker decides subsorting by recursion on a bound on the size of the two sorts
(`StrSort.leN`), because its rules recurse into either sort, or into both. -/

mutual
/-- The number of constructors in a sort, counting each field of a tuple. -/
def StrSort.size : StrSort → Nat
  | .str | .strPlus | .lit _ => 1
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
  | .str | .strPlus | .lit _ => by simp [StrSort.size]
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

/-- A discriminator: what is known about the beginning of every string of a sort. -/
inductive Disc where
  /-- The sort admits at most the one string `s`. -/
  | exact (s : List Char)
  /-- Every string of the sort begins with `p`. -/
  | startsWith (p : List Char)
  deriving DecidableEq, Repr, Inhabited

/-- The known beginning of the strings. -/
def Disc.str : Disc → List Char
  | .exact s | .startsWith s => s

/-- The discriminator of the strings `s ++ t`, where `t` has discriminator `D`. -/
def Disc.prepend (s : List Char) : Disc → Disc
  | .exact t => .exact (s ++ t)
  | .startsWith p => .startsWith (s ++ p)

/-- The discriminator of the strings `s ++ d :: t`, where `s` has discriminator `D` and `t` has
discriminator `E`. -/
def Disc.cat : Disc → Char → Disc → Disc
  | .exact s, d, E => E.prepend (s ++ [d])
  | .startsWith p, _, _ => .startsWith p

/-- Whether no string can have both discriminators. -/
def Disc.disjoint : Disc → Disc → Bool
  | .exact s, .exact t => s != t
  | .exact s, .startsWith p | .startsWith p, .exact s => !p.isPrefixOf s
  | .startsWith p, .startsWith q => !p.isPrefixOf q && !q.isPrefixOf p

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

end SchemaTypes.Surface
