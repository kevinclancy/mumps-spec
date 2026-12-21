/-!
# Canonical numbers

MUMPS stores a number as a string in *canonical form*, and a subscript that has this form is
collated as a number. The canonical numbers are `0` and the strings `n` and `-n`, where `n` is
positive: an integer part without leading zeros, then, if the number is not whole, a point and a
fractional part without trailing zeros. A number below one has no integer part: `.5`, not `0.5`.

* `isCanon pos l` decides whether `l` is a canonical number, and a positive one if `pos`. The sorts
  `num` and `pos` (`StrSort.num`) admit these strings. `isCanonPos_iff` states the grammar
  declaratively.
* `isCanonPrefix pos l` decides whether `l` can be continued to such a number
  (`isCanonPrefix_iff`). The discriminator of the sorts uses it.

The number of digits is not limited. A MUMPS implementation has a limit (18 significant digits in
GT.M, for example), beyond which it treats a string of this form as text.

The functions are structurally recursive on lists of characters, so that the kernel can evaluate
them.
-/

namespace SchemaTypes.Surface

/-- A fractional part: digits, the last of which is not `0`. -/
def isFrac : List Char → Bool
  | [] => false
  | c :: l => c.isDigit && (isFrac l || (l.isEmpty && c != '0'))

/-- What follows the first digit of a positive number: digits, then possibly a point and a
fractional part. -/
def isNumTail : List Char → Bool
  | [] => true
  | c :: l => (c.isDigit && isNumTail l) || (c == '.' && isFrac l)

/-- A positive canonical number. -/
def isCanonPos : List Char → Bool
  | [] => false
  | c :: l => (c.isDigit && c != '0' && isNumTail l) || (c == '.' && isFrac l)

/-- A canonical number; a positive one, if `pos`. -/
def isCanon (pos : Bool) (l : List Char) : Bool :=
  isCanonPos l || (!pos && (l == ['0'] || (l.head? == some '-' && isCanonPos l.tail)))

/-- The beginnings of what follows the first digit of a positive number. -/
def isNumTailPrefix : List Char → Bool
  | [] => true
  | c :: l => (c.isDigit && isNumTailPrefix l) || (c == '.' && l.all Char.isDigit)

/-- The beginnings of positive canonical numbers. -/
def isCanonPosPrefix : List Char → Bool
  | [] => true
  | c :: l => (c.isDigit && c != '0' && isNumTailPrefix l) || (c == '.' && l.all Char.isDigit)

/-- The beginnings of canonical numbers; of positive ones, if `pos`. -/
def isCanonPrefix (pos : Bool) (l : List Char) : Bool :=
  isCanonPosPrefix l ||
    (!pos && (l == ['0'] || (l.head? == some '-' && isCanonPosPrefix l.tail)))

/-- The characters of canonical numbers; of positive ones, if `pos`. -/
def isNumChar (pos : Bool) (ch : Char) : Bool :=
  ch.isDigit || ch == '.' || (!pos && ch == '-')

/-! ## Simple facts -/

theorem isCanon_nonempty {pos : Bool} {l : List Char} (h : isCanon pos l = true) : l ≠ [] := by
  rintro rfl
  cases pos <;> simp [isCanon, isCanonPos] at h

/-- A positive canonical number is a canonical number. -/
theorem isCanon_mono {p q : Bool} (hpq : p = true → q = true) {l : List Char}
    (h : isCanon q l = true) : isCanon p l = true := by
  cases p with
  | true => rw [hpq rfl] at h; exact h
  | false =>
    cases q with
    | false => exact h
    | true => simp_all [isCanon]

theorem isNumChar_mono {p q : Bool} (hpq : p = true → q = true) {ch : Char}
    (h : isNumChar q ch = true) : isNumChar p ch = true := by
  cases p with
  | true => rw [hpq rfl] at h; exact h
  | false =>
    cases q with
    | false => exact h
    | true => simp only [isNumChar, Bool.not_true, Bool.false_and, Bool.or_false] at h
              simp [isNumChar, h]

theorem isFrac_digits : ∀ {l : List Char}, isFrac l = true → ∀ ch ∈ l, ch.isDigit = true
  | [], h => by simp [isFrac] at h
  | [c], h => by simp_all [isFrac]
  | c :: d :: l, h => by
    simp only [isFrac, List.isEmpty_cons, Bool.false_and, Bool.or_false,
      Bool.and_eq_true (a := c.isDigit)] at h
    intro ch hch
    rcases List.mem_cons.mp hch with rfl | hch
    · exact h.1
    · exact isFrac_digits (l := d :: l) h.2 ch hch

theorem isNumTail_chars : ∀ {l : List Char}, isNumTail l = true →
    ∀ ch ∈ l, ch.isDigit = true ∨ ch = '.'
  | [], _ => nofun
  | c :: l, h => by
    simp only [isNumTail, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    intro ch hch
    rcases List.mem_cons.mp hch with rfl | hch
    · exact h.imp And.left And.left
    · rcases h with h | h
      · exact isNumTail_chars h.2 ch hch
      · exact Or.inl (isFrac_digits h.2 ch hch)

theorem isCanonPos_chars : ∀ {l : List Char}, isCanonPos l = true →
    ∀ ch ∈ l, ch.isDigit = true ∨ ch = '.'
  | [], h => by simp [isCanonPos] at h
  | c :: l, h => by
    simp only [isCanonPos, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    intro ch hch
    rcases List.mem_cons.mp hch with rfl | hch
    · exact h.imp (·.1.1) And.left
    · rcases h with h | h
      · exact isNumTail_chars h.2 ch hch
      · exact Or.inl (isFrac_digits h.2 ch hch)

/-- The characters of a canonical number. -/
theorem isCanon_chars {pos : Bool} {l : List Char} (h : isCanon pos l = true) :
    ∀ ch ∈ l, isNumChar pos ch = true := by
  have hp : ∀ {l : List Char}, isCanonPos l = true → ∀ ch ∈ l, isNumChar pos ch = true := by
    intro l h ch hch
    rcases isCanonPos_chars h ch hch with h | h <;> simp [isNumChar, h]
  simp only [isCanon, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with h | ⟨hpos, rfl | ⟨hhd, h⟩⟩
  · exact hp h
  · intro ch hch; simp only [List.mem_singleton] at hch; subst hch; simp [isNumChar]
  · cases l with
    | nil => simp at hhd
    | cons c l =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      intro ch hch
      rcases List.mem_cons.mp hch with rfl | hch
      · simp [isNumChar, hpos]
      · exact hp h ch hch

/-! ## Prefixes -/

theorem isNumTail_prefix : ∀ {q l : List Char}, isNumTail (q ++ l) = true →
    isNumTailPrefix q = true
  | [], _, _ => rfl
  | c :: q, l, h => by
    simp only [List.cons_append, isNumTail, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [isNumTailPrefix, Bool.or_eq_true, Bool.and_eq_true]
    rcases h with h | h
    · exact Or.inl ⟨h.1, isNumTail_prefix h.2⟩
    · exact Or.inr ⟨h.1, List.all_eq_true.mpr fun ch hch =>
        isFrac_digits h.2 ch (List.mem_append_left _ hch)⟩

theorem isCanonPos_prefix : ∀ {q l : List Char}, isCanonPos (q ++ l) = true →
    isCanonPosPrefix q = true
  | [], _, _ => rfl
  | c :: q, l, h => by
    simp only [List.cons_append, isCanonPos, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [isCanonPosPrefix, Bool.or_eq_true, Bool.and_eq_true]
    rcases h with h | h
    · exact Or.inl ⟨h.1, isNumTail_prefix h.2⟩
    · exact Or.inr ⟨h.1, List.all_eq_true.mpr fun ch hch =>
        isFrac_digits h.2 ch (List.mem_append_left _ hch)⟩

theorem isFrac_snoc_one : ∀ {l : List Char}, l.all Char.isDigit = true →
    isFrac (l ++ ['1']) = true
  | [], _ => by decide
  | c :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [isFrac, h.1, isFrac_snoc_one h.2]

theorem isNumTailPrefix_extend : ∀ {q : List Char}, isNumTailPrefix q = true →
    ∃ t, isNumTail (q ++ t) = true
  | [], _ => ⟨[], rfl⟩
  | c :: q, h => by
    simp only [isNumTailPrefix, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hc, h⟩ | ⟨hc, h⟩
    · obtain ⟨t, ht⟩ := isNumTailPrefix_extend h
      exact ⟨t, by simp [isNumTail, hc, ht]⟩
    · exact ⟨['1'], by simp only [List.cons_append, isNumTail, hc, isFrac_snoc_one h]; simp⟩

theorem isCanonPosPrefix_extend : ∀ {q : List Char}, isCanonPosPrefix q = true →
    ∃ t, isCanonPos (q ++ t) = true
  | [], _ => ⟨['1'], by decide⟩
  | c :: q, h => by
    simp only [isCanonPosPrefix, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hc, h⟩ | ⟨hc, h⟩
    · obtain ⟨t, ht⟩ := isNumTailPrefix_extend h
      exact ⟨t, by simp only [List.cons_append, isCanonPos, hc.1, hc.2, ht]; simp⟩
    · exact ⟨['1'], by simp only [List.cons_append, isCanonPos, hc, isFrac_snoc_one h]; simp⟩

/-- `isCanonPrefix` is exact: it accepts the strings that some canonical number begins with. -/
theorem isCanonPrefix_iff {pos : Bool} {q : List Char} :
    isCanonPrefix pos q = true ↔ ∃ t, isCanon pos (q ++ t) = true := by
  constructor
  · intro h
    simp only [isCanonPrefix, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at h
    rcases h with h | ⟨rfl, rfl | ⟨hhd, h⟩⟩
    · obtain ⟨t, ht⟩ := isCanonPosPrefix_extend h
      exact ⟨t, by simp [isCanon, ht]⟩
    · exact ⟨[], by decide⟩
    · cases q with
      | nil => simp at hhd
      | cons c q =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        obtain ⟨t, ht⟩ := isCanonPosPrefix_extend h
        exact ⟨t, by simpa [isCanon] using Or.inr ht⟩
  · rintro ⟨t, h⟩
    simp only [isCanon, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    simp only [isCanonPrefix, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
    rcases h with h | ⟨hpos, h | ⟨hhd, h⟩⟩
    · exact Or.inl (isCanonPos_prefix h)
    · cases q with
      | nil => exact Or.inl rfl
      | cons c q => simp at h; exact Or.inr ⟨hpos, Or.inl (by simp [h])⟩
    · cases q with
      | nil => exact Or.inl rfl
      | cons c q => exact Or.inr ⟨hpos, Or.inr ⟨hhd, isCanonPos_prefix h⟩⟩

/-! ## The grammar -/

theorem isFrac_iff : ∀ {l : List Char}, isFrac l = true ↔
    l ≠ [] ∧ (∀ ch ∈ l, ch.isDigit = true) ∧ l.getLast? ≠ some '0'
  | [] => by simp [isFrac]
  | [c] => by simp [isFrac]
  | c :: d :: l => by
    have ih := isFrac_iff (l := d :: l)
    rw [isFrac, Bool.and_eq_true, List.isEmpty_cons, Bool.false_and, Bool.or_false, ih]
    simp [List.getLast?_cons_cons, and_assoc]

theorem isNumTail_iff : ∀ {l : List Char}, isNumTail l = true ↔
    ∃ ip fp, (∀ ch ∈ ip, ch.isDigit = true) ∧
      ((fp = [] ∧ l = ip) ∨ (isFrac fp = true ∧ l = ip ++ '.' :: fp))
  | [] => by simp only [isNumTail, true_iff]; exact ⟨[], [], nofun, .inl ⟨rfl, rfl⟩⟩
  | c :: l => by
    simp only [isNumTail, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      isNumTail_iff (l := l)]
    constructor
    · rintro (⟨hc, ip, fp, hip, h⟩ | ⟨rfl, h⟩)
      · refine ⟨c :: ip, fp, ?_, ?_⟩
        · intro ch hch
          rcases List.mem_cons.mp hch with rfl | hch
          · exact hc
          · exact hip ch hch
        · rcases h with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
          · exact .inl ⟨h₁, rfl⟩
          · exact .inr ⟨h₁, rfl⟩
      · exact ⟨[], l, nofun, .inr ⟨h, rfl⟩⟩
    · rintro ⟨ip, fp, hip, h⟩
      cases ip with
      | nil =>
        rcases h with ⟨_, h⟩ | ⟨h₁, h⟩
        · cases h
        · simp only [List.nil_append, List.cons.injEq] at h
          exact .inr ⟨h.1, h.2 ▸ h₁⟩
      | cons d ip =>
        have hd := hip d (List.mem_cons_self ..)
        have hip' := fun ch hch => hip ch (List.mem_cons_of_mem _ hch)
        rcases h with ⟨h₁, h⟩ | ⟨h₁, h⟩
        · simp only [List.cons.injEq] at h
          exact .inl ⟨h.1 ▸ hd, ip, fp, hip', .inl ⟨h₁, h.2⟩⟩
        · simp only [List.cons_append, List.cons.injEq] at h
          exact .inl ⟨h.1 ▸ hd, ip, fp, hip', .inr ⟨h₁, h.2⟩⟩

/-- The positive canonical numbers: an integer part `ip` of digits that does not begin with `0`,
alone and nonempty, or followed by a point and a nonempty fractional part `fp` of digits that does
not end with `0`. -/
theorem isCanonPos_iff {l : List Char} : isCanonPos l = true ↔
    ∃ ip fp, (∀ ch ∈ ip, ch.isDigit = true) ∧ ip.head? ≠ some '0' ∧
      ((ip ≠ [] ∧ l = ip) ∨ (isFrac fp = true ∧ l = ip ++ '.' :: fp)) := by
  cases l with
  | nil => simp [isCanonPos]
  | cons c l =>
    simp only [isCanonPos, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      isNumTail_iff]
    constructor
    · rintro (⟨⟨hc, hc0⟩, ip, fp, hip, h⟩ | ⟨rfl, h⟩)
      · refine ⟨c :: ip, fp, ?_, by simpa using hc0, ?_⟩
        · intro ch hch
          rcases List.mem_cons.mp hch with rfl | hch
          · exact hc
          · exact hip ch hch
        · rcases h with ⟨_, rfl⟩ | ⟨h₁, rfl⟩
          · exact .inl ⟨by simp, rfl⟩
          · exact .inr ⟨h₁, rfl⟩
      · exact ⟨[], l, nofun, by simp, .inr ⟨h, rfl⟩⟩
    · rintro ⟨ip, fp, hip, hip0, h⟩
      cases ip with
      | nil =>
        rcases h with ⟨h₁, _⟩ | ⟨h₁, h⟩
        · exact absurd rfl h₁
        · simp only [List.nil_append, List.cons.injEq] at h
          exact .inr ⟨h.1, h.2 ▸ h₁⟩
      | cons d ip =>
        have hd := hip d (List.mem_cons_self ..)
        have hip' := fun ch hch => hip ch (List.mem_cons_of_mem _ hch)
        have hd0 : ¬ d = '0' := by simpa using hip0
        rcases h with ⟨_, h⟩ | ⟨h₁, h⟩
        · simp only [List.cons.injEq] at h
          exact .inl ⟨h.1 ▸ ⟨hd, hd0⟩, ip, [], hip', .inl ⟨rfl, h.2⟩⟩
        · simp only [List.cons_append, List.cons.injEq] at h
          exact .inl ⟨h.1 ▸ ⟨hd, hd0⟩, ip, fp, hip', .inr ⟨h₁, h.2⟩⟩

/-- The canonical numbers: the positive ones, `0`, and the negations of the positive ones. -/
theorem isCanon_iff {l : List Char} : isCanon false l = true ↔
    isCanonPos l = true ∨ l = ['0'] ∨ ∃ m, l = '-' :: m ∧ isCanonPos m = true := by
  cases l with
  | nil => simp [isCanon]
  | cons c l => simp [isCanon, and_assoc]

theorem isCanon_true {l : List Char} : isCanon true l = isCanonPos l := by simp [isCanon]

end SchemaTypes.Surface
