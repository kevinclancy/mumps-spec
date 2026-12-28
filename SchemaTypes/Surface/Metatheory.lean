import SchemaTypes.Surface.Judgments

/-!
# Basic metatheory

Subsorting and subkinding are preorders. For predicate sorts this rests on derivation of
functional dependencies being a preorder (`FunDep.derives_of_mem`, `FunDep.derives_trans`).
A subsort has the fields of its supersorts (`StrSort.Le.proj`).
-/

namespace SchemaTypes.Surface

namespace Forall₂

theorem refl {R : α → α → Prop} : ∀ {l : List α}, (∀ a ∈ l, R a a) → Forall₂ R l l
  | [], _ => .nil
  | a :: l, h => .cons (h a (by simp)) (refl fun b hb => h b (by simp [hb]))

theorem trans {R : α → α → Prop} (t : ∀ a b c, R a b → R b c → R a c) :
    ∀ {l₁ l₂ l₃ : List α}, Forall₂ R l₁ l₂ → Forall₂ R l₂ l₃ → Forall₂ R l₁ l₃
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ h₂, .cons h₃ h₄ => .cons (t _ _ _ h₁ h₃) (trans t h₂ h₄)

end Forall₂

/-! ## String subsorting -/

mutual
theorem StrSort.Le.refl : ∀ (c : StrSort), c ≤ c
  | .str => .str
  | .strPlus => .strPlus rfl
  | .num pos => .num (by cases pos <;> rfl)
  | .lit _ => .lit
  | .tuple x c rest => StrSort.Le.reflRest rest x c (StrSort.Le.refl c)
  | .union alts => .unionL fun a ha => .unionR ha (StrSort.Le.reflAll alts a ha)
  | .without c cs => .withoutR (.withoutL (StrSort.Le.refl c)) fun ch hch => by
      simp [StrSort.chars, hch]
  | .numTuple _ _ _ c => .numTuple id (StrSort.Le.refl c)
  | .only c cs => .onlyR (.onlyL (StrSort.Le.refl c)) <| StrSort.within_iff.mpr
      ⟨rfl, fun ch hch => by
        simp only [StrSort.chars, Bool.and_eq_true, List.contains_iff_mem] at hch
        exact hch.2⟩
theorem StrSort.Le.reflRest : ∀ (rest : List (Char × Bool × String × StrSort)) (x : String) (c : StrSort),
    c ≤ c → StrSort.tuple x c rest ≤ StrSort.tuple x c rest
  | [], _, _, hc => .field hc
  | (_, _, y, e) :: r, _, _, hc => .tuple id hc (StrSort.Le.reflRest r y e (StrSort.Le.refl e))
theorem StrSort.Le.reflAll : ∀ (alts : List StrSort), ∀ a ∈ alts, a ≤ a
  | b :: r, a, ha => by
    cases ha with
    | head => exact StrSort.Le.refl b
    | tail _ ha => exact StrSort.Le.reflAll r a ha
end

mutual
/-- A sort of canonical numbers is a sort of nonempty strings. -/
theorem StrSort.numeric_nonempty {pos : Bool} : ∀ (c : StrSort), c.numeric pos = true →
    c.nonempty = true
  | .str, h | .strPlus, h | .tuple _ _ (_ :: _), h | .numTuple .., h => by
    simp [StrSort.numeric] at h
  | .lit s, h => by
    simp only [StrSort.numeric] at h
    simp only [StrSort.nonempty, bne_iff_ne, ne_eq]
    exact fun hs => isCanon_nonempty h (by simp [hs])
  | .num _, _ => rfl
  | .tuple _ c [], h => by
    simp only [StrSort.numeric] at h
    simpa only [StrSort.nonempty] using StrSort.numeric_nonempty c h
  | .union alts, h => by
    simp only [StrSort.numeric] at h
    simpa only [StrSort.nonempty] using StrSort.numericAll_nonempty alts h
  | .without c _, h | .only c _, h => by
    simp only [StrSort.numeric] at h
    simpa only [StrSort.nonempty] using StrSort.numeric_nonempty c h
theorem StrSort.numericAll_nonempty {pos : Bool} : ∀ (alts : List StrSort),
    StrSort.numericAll pos alts = true → StrSort.nonemptyAll alts = true
  | [], _ => rfl
  | a :: r, h => by
    simp only [StrSort.numericAll, Bool.and_eq_true] at h
    simp only [StrSort.nonemptyAll, Bool.and_eq_true]
    exact ⟨StrSort.numeric_nonempty a h.1, StrSort.numericAll_nonempty r h.2⟩
end

mutual
/-- The characters of a sort of canonical numbers. -/
theorem StrSort.numeric_chars {pos : Bool} {ch : Char} : ∀ (c : StrSort), c.numeric pos = true →
    c.chars ch = true → isNumChar pos ch = true
  | .str, h, _ | .strPlus, h, _ | .tuple _ _ (_ :: _), h, _ | .numTuple .., h, _ => by
    simp [StrSort.numeric] at h
  | .lit s, h, hc => by
    simp only [StrSort.numeric] at h
    simp only [StrSort.chars, List.contains_iff_mem] at hc
    exact isCanon_chars h ch hc
  | .num q, h, hc => isNumChar_mono (q := q) (by
      rintro rfl; simpa only [StrSort.numeric, Bool.not_true, Bool.false_or] using h) hc
  | .tuple _ c [], h, hc => by
    simp only [StrSort.numeric] at h
    rw [StrSort.chars_tuple_nil] at hc
    exact StrSort.numeric_chars c h hc
  | .union alts, h, hc => by
    simp only [StrSort.numeric] at h
    simp only [StrSort.chars] at hc
    exact StrSort.numericAll_chars alts h hc
  | .without c _, h, hc | .only c _, h, hc => by
    simp only [StrSort.numeric] at h
    simp only [StrSort.chars, Bool.and_eq_true] at hc
    exact StrSort.numeric_chars c h hc.1
theorem StrSort.numericAll_chars {pos : Bool} {ch : Char} : ∀ (alts : List StrSort),
    StrSort.numericAll pos alts = true → StrSort.charsAny alts ch = true →
    isNumChar pos ch = true
  | [], _, hc => by simp [StrSort.charsAny] at hc
  | a :: r, h, hc => by
    simp only [StrSort.numericAll, Bool.and_eq_true] at h
    simp only [StrSort.charsAny, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact StrSort.numeric_chars a h.1 hc
    · exact StrSort.numericAll_chars r h.2 hc
end

mutual
/-- A sort of positive canonical numbers is a sort of canonical numbers. -/
theorem StrSort.numeric_mono {p q : Bool} (hpq : p = true → q = true) : ∀ (c : StrSort),
    c.numeric q = true → c.numeric p = true
  | .str, h | .strPlus, h | .tuple _ _ (_ :: _), h | .numTuple .., h => by
    simp [StrSort.numeric] at h
  | .lit s, h => by
    simp only [StrSort.numeric] at h ⊢
    exact isCanon_mono hpq h
  | .num r, h => by
    simp only [StrSort.numeric] at h ⊢
    cases p with
    | false => rfl
    | true => rw [hpq rfl] at h; exact h
  | .tuple _ c [], h | .without c _, h | .only c _, h => by
    simp only [StrSort.numeric] at h ⊢
    exact StrSort.numeric_mono hpq c h
  | .union alts, h => by
    simp only [StrSort.numeric] at h ⊢
    exact StrSort.numericAll_mono hpq alts h
theorem StrSort.numericAll_mono {p q : Bool} (hpq : p = true → q = true) :
    ∀ (alts : List StrSort), StrSort.numericAll q alts = true → StrSort.numericAll p alts = true
  | [], _ => rfl
  | a :: r, h => by
    simp only [StrSort.numericAll, Bool.and_eq_true] at h ⊢
    exact ⟨StrSort.numeric_mono hpq a h.1, StrSort.numericAll_mono hpq r h.2⟩
end

mutual
/-- A sort of canonical numbers has finitely many characters. -/
theorem StrSort.numeric_finite {pos : Bool} : ∀ (c : StrSort), c.numeric pos = true →
    c.charList.isSome = true
  | .str, h | .strPlus, h | .tuple _ _ (_ :: _), h | .numTuple .., h => by
    simp [StrSort.numeric] at h
  | .lit _, _ | .num _, _ | .only _ _, _ => rfl
  | .tuple _ c [], h => by
    have := StrSort.numeric_finite c (by simpa only [StrSort.numeric] using h)
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp this
    simp [StrSort.charList, StrSort.charListRest, hl, appendAll]
  | .union alts, h => StrSort.numericAll_finite alts (by simpa only [StrSort.numeric] using h)
  | .without c _, h => by
    simpa [StrSort.charList] using
      StrSort.numeric_finite c (by simpa only [StrSort.numeric] using h)
theorem StrSort.numericAll_finite {pos : Bool} : ∀ (alts : List StrSort),
    StrSort.numericAll pos alts = true → (StrSort.charListAny alts).isSome = true
  | [], _ => rfl
  | a :: r, h => by
    simp only [StrSort.numericAll, Bool.and_eq_true] at h
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (StrSort.numeric_finite a h.1)
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (StrSort.numericAll_finite r h.2)
    simp [StrSort.charListAny, hl, hm, appendAll]
end

mutual
/-- The first characters of a sort of canonical numbers. -/
theorem StrSort.numeric_first {pos : Bool} {ch : Char} : ∀ (c : StrSort), c.numeric pos = true →
    c.first ch = true → isCanonPrefix pos [ch] = true
  | .str, h, _ | .strPlus, h, _ | .tuple _ _ (_ :: _), h, _ | .numTuple .., h, _ => by
    simp [StrSort.numeric] at h
  | .lit s, h, hc => by
    simp only [StrSort.numeric] at h
    simp only [StrSort.first, beq_iff_eq] at hc
    cases hs : s.toList with
    | nil => simp [hs] at hc
    | cons a l =>
      simp only [hs, List.head?_cons, Option.some.injEq] at hc
      subst hc
      exact isCanonPrefix_iff.mpr ⟨l, by simpa [hs] using h⟩
  | .num q, h, hc => isCanonPrefix_mono (q := q) (by
      rintro rfl; simpa only [StrSort.numeric, Bool.not_true, Bool.false_or] using h) hc
  | .tuple _ c [], h, hc => by
    simp only [StrSort.numeric] at h
    simp only [StrSort.first] at hc
    exact StrSort.numeric_first c h hc
  | .union alts, h, hc => by
    simp only [StrSort.numeric] at h
    simp only [StrSort.first] at hc
    exact StrSort.numericAll_first alts h hc
  | .without c _, h, hc | .only c _, h, hc => by
    simp only [StrSort.numeric] at h
    simp only [StrSort.first, Bool.and_eq_true] at hc
    exact StrSort.numeric_first c h hc.1
theorem StrSort.numericAll_first {pos : Bool} {ch : Char} : ∀ (alts : List StrSort),
    StrSort.numericAll pos alts = true → StrSort.firstAny alts ch = true →
    isCanonPrefix pos [ch] = true
  | [], _, hc => by simp [StrSort.firstAny] at hc
  | a :: r, h, hc => by
    simp only [StrSort.numericAll, Bool.and_eq_true] at h
    simp only [StrSort.firstAny, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact StrSort.numeric_first a h.1 hc
    · exact StrSort.numericAll_first r h.2 hc
end

/-- A subsort of a sort of canonical numbers is a sort of canonical numbers. -/
theorem StrSort.Le.numeric {c d : StrSort} {pos : Bool} (h : c ≤ d) (hd : d.numeric pos = true) :
    c.numeric pos = true := by
  induction h with
  | str | strPlus | tuple | numTuple => simp [StrSort.numeric] at hd
  | @num _ q h =>
    refine StrSort.numeric_mono (q := q) ?_ _ h
    rintro rfl
    simpa only [StrSort.numeric, Bool.not_true, Bool.false_or] using hd
  | lit => exact hd
  | field _ ih => simp only [StrSort.numeric] at hd ⊢; exact ih hd
  | unionL _ ih =>
    simp only [StrSort.numeric, StrSort.numericAll_eq, List.all_eq_true]
    exact fun a ha => ih a ha hd
  | unionR ha _ ih =>
    simp only [StrSort.numeric, StrSort.numericAll_eq, List.all_eq_true] at hd
    exact ih (hd _ ha)
  | withoutL _ ih | onlyL _ ih => simp only [StrSort.numeric]; exact ih hd
  | withoutR _ _ ih | onlyR _ _ ih => simp only [StrSort.numeric] at hd; exact ih hd

/-- A subsort of a sort of nonempty strings is a sort of nonempty strings. -/
theorem StrSort.Le.nonempty {c d : StrSort} (h : c ≤ d) (hd : d.nonempty = true) :
    c.nonempty = true := by
  induction h with
  | str => simp [StrSort.nonempty] at hd
  | strPlus h => exact h
  | num h => exact StrSort.numeric_nonempty _ h
  | lit => exact hd
  | field _ ih => exact ih (by simpa [StrSort.nonempty] using hd)
  | numTuple => rfl
  | tuple ho _ _ ih₀ _ =>
    simp only [StrSort.nonempty, Bool.or_eq_true, Bool.not_eq_true'] at hd ⊢
    rcases hd with hd | hd
    · exact .inl (Bool.eq_false_iff.mpr fun h => by simp [ho h] at hd)
    · exact .inr (ih₀ hd)
  | unionL _ ih =>
    simp only [StrSort.nonempty, StrSort.nonemptyAll_eq, List.all_eq_true]
    exact fun a ha => ih a ha hd
  | unionR ha _ ih =>
    simp only [StrSort.nonempty, StrSort.nonemptyAll_eq, List.all_eq_true] at hd
    exact ih (hd _ ha)
  | withoutL _ ih | onlyL _ ih => exact ih hd
  | withoutR _ _ ih | onlyR _ _ ih => exact ih hd

/-- The characters of a subsort are characters of the sort. -/
theorem StrSort.Le.chars {c d : StrSort} (h : c ≤ d) {ch : Char} (hc : c.chars ch = true) :
    d.chars ch = true := by
  induction h with
  | str | strPlus => rfl
  | num h => exact StrSort.numeric_chars _ h hc
  | lit => exact hc
  | field _ ih =>
    rw [StrSort.chars_tuple_nil] at hc ⊢; exact ih hc
  | tuple _ _ _ ih₀ ih₁ =>
    rw [StrSort.chars_tuple_cons] at hc ⊢
    simp only [Bool.or_eq_true] at hc ⊢
    rcases hc with (hc | hc) | hc
    · exact Or.inl (Or.inl (ih₀ hc))
    · exact Or.inl (Or.inr hc)
    · exact Or.inr (ih₁ hc)
  | numTuple hpos _ ih =>
    simp only [StrSort.chars, Bool.or_eq_true] at hc ⊢
    exact hc.imp (isNumChar_mono hpos) ih
  | unionL _ ih =>
    simp only [StrSort.chars, StrSort.charsAny_eq, List.any_eq_true] at hc
    obtain ⟨a, ha, hc⟩ := hc
    exact ih a ha hc
  | unionR ha _ ih =>
    simp only [StrSort.chars, StrSort.charsAny_eq, List.any_eq_true]
    exact ⟨_, ha, ih hc⟩
  | withoutL _ ih | onlyL _ ih =>
    simp only [StrSort.chars, Bool.and_eq_true] at hc
    exact ih hc.1
  | onlyR _ hw ih =>
    simp only [StrSort.chars, Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨ih hc, (StrSort.within_iff.mp hw).2 _ hc⟩
  | @withoutR _ _ cs _ hcs ih =>
    simp only [StrSort.chars, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨ih hc, ?_⟩
    cases hm : cs.contains ch
    · rfl
    · rw [hcs ch (List.contains_iff_mem.mp hm)] at hc; cases hc

/-- A subsort of a sort with finitely many characters has finitely many. -/
theorem StrSort.Le.finite {c d : StrSort} (h : c ≤ d) (hd : d.charList.isSome = true) :
    c.charList.isSome = true := by
  have app : ∀ {a b : Option (List Char)},
      (appendAll a b).isSome = true ↔ a.isSome = true ∧ b.isSome = true := by
    intro a b; cases a <;> cases b <;> simp [appendAll]
  have any : ∀ {alts : List StrSort}, (StrSort.charListAny alts).isSome = true ↔
      ∀ a ∈ alts, a.charList.isSome = true := by
    intro alts
    induction alts with
    | nil => simp [StrSort.charListAny]
    | cons a r ih => simp [StrSort.charListAny, app, ih]
  induction h with
  | str | strPlus => simp [StrSort.charList] at hd
  | num h => exact StrSort.numeric_finite _ h
  | lit => exact hd
  | field _ ih =>
    simp only [StrSort.charList, app] at hd ⊢
    exact ⟨ih hd.1, hd.2⟩
  | tuple _ _ _ ih₀ ih₁ =>
    simp only [StrSort.charList, StrSort.charListRest, app] at hd ih₁ ⊢
    exact ⟨ih₀ hd.1, rfl, ih₁ hd.2.2⟩
  | numTuple _ _ ih => simp only [StrSort.charList, app] at hd ⊢; exact ⟨rfl, ih hd.2⟩
  | unionL _ ih => exact any.mpr fun a ha => ih a ha hd
  | unionR ha _ ih => exact ih (any.mp hd _ ha)
  | withoutL _ ih => simpa [StrSort.charList] using ih hd
  | withoutR _ _ ih => exact ih (by simpa [StrSort.charList] using hd)
  | onlyL => rfl
  | onlyR _ hw _ => exact (StrSort.within_iff.mp hw).1

/-- A subsort of a sort whose strings contain only the characters `cs` is another one. -/
theorem StrSort.Le.within {c d : StrSort} {cs : List Char} (h : c ≤ d) (hd : d.within cs = true) :
    c.within cs = true :=
  have ⟨h₁, h₂⟩ := StrSort.within_iff.mp hd
  StrSort.within_iff.mpr ⟨h.finite h₁, fun ch hc => h₂ ch (h.chars hc)⟩

mutual
/-- The first characters of a sort are characters of the sort. -/
theorem StrSort.first_chars {ch : Char} : ∀ (c : StrSort), c.first ch = true → c.chars ch = true
  | .str, _ | .strPlus, _ => rfl
  | .lit s, h => by
    simp only [StrSort.first, beq_iff_eq] at h
    simpa [StrSort.chars] using List.mem_of_mem_head? h
  | .num pos, h => by
    obtain ⟨t, ht⟩ := isCanonPrefix_iff.mp h
    exact isCanon_chars ht ch (by simp)
  | .tuple _ c [], h => by
    simp only [StrSort.first] at h
    rw [StrSort.chars_tuple_nil]; exact StrSort.first_chars c h
  | .tuple _ c ((d, _, y, e) :: r), h => by
    simp only [StrSort.first, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [StrSort.chars_tuple_cons, Bool.or_eq_true]
    exact .inl (h.imp (StrSort.first_chars c) (·.2))
  | .numTuple _ pos _ e, h => by
    obtain ⟨t, ht⟩ := isCanonPrefix_iff.mp h
    simp only [StrSort.chars, Bool.or_eq_true]
    exact .inl (isCanon_chars ht ch (by simp))
  | .union alts, h => StrSort.firstAny_chars alts h
  | .without c _, h | .only c _, h => by
    simp only [StrSort.first, Bool.and_eq_true] at h
    simp only [StrSort.chars, Bool.and_eq_true]
    exact ⟨StrSort.first_chars c h.1, h.2⟩
theorem StrSort.firstAny_chars {ch : Char} : ∀ (alts : List StrSort),
    StrSort.firstAny alts ch = true → StrSort.charsAny alts ch = true
  | [], h => by simp [StrSort.firstAny] at h
  | a :: r, h => by
    simp only [StrSort.firstAny, Bool.or_eq_true] at h
    simp only [StrSort.charsAny, Bool.or_eq_true]
    exact h.imp (StrSort.first_chars a) (StrSort.firstAny_chars r)
end

/-- The first characters of a subsort are first characters of the sort. -/
theorem StrSort.Le.first {c d : StrSort} (h : c ≤ d) {ch : Char} (hc : c.first ch = true) :
    d.first ch = true := by
  induction h with
  | str | strPlus => rfl
  | num h => exact StrSort.numeric_first _ h hc
  | lit => exact hc
  | field _ ih => simp only [StrSort.first] at hc ⊢; exact ih hc
  | @tuple _ _ c₀ d₀ _ _ _ _ _ _ _ _ _ _ h₀ _ ih₀ _ =>
    simp only [StrSort.first, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hc ⊢
    refine hc.imp ih₀ fun ⟨hn, hδ⟩ => ⟨?_, hδ⟩
    cases hd : d₀.nonempty
    · rfl
    · rw [StrSort.Le.nonempty h₀ hd] at hn; cases hn
  | numTuple hpos _ _ => simp only [StrSort.first] at hc ⊢; exact isCanonPrefix_mono hpos hc
  | unionL _ ih =>
    simp only [StrSort.first, StrSort.firstAny_eq, List.any_eq_true] at hc
    obtain ⟨a, ha, hc⟩ := hc
    exact ih a ha hc
  | unionR ha _ ih =>
    simp only [StrSort.first, StrSort.firstAny_eq, List.any_eq_true]
    exact ⟨_, ha, ih hc⟩
  | withoutL _ ih | onlyL _ ih =>
    simp only [StrSort.first, Bool.and_eq_true] at hc
    exact ih hc.1
  | @withoutR c _ cs _ hcs ih =>
    simp only [StrSort.first, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨ih hc, ?_⟩
    cases hm : cs.contains ch
    · rfl
    · have := StrSort.first_chars c hc
      rw [hcs ch (List.contains_iff_mem.mp hm)] at this; cases this
  | @onlyR c _ _ _ hw ih =>
    simp only [StrSort.first, Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨ih hc, (StrSort.within_iff.mp hw).2 _ (StrSort.first_chars c hc)⟩

/-- If the strings of `d` do not continue a number, those of a subsort do not either. -/
theorem StrSort.Le.endsNum {c d : StrSort} (h : c ≤ d) (hd : d.endsNum = true) :
    c.endsNum = true := by
  simp only [StrSort.endsNum, List.all_eq_true, Bool.not_eq_true'] at hd ⊢
  intro ch hch
  cases hc : c.first ch
  · rfl
  · rw [← hd ch hch, h.first hc]

mutual
/-- The characters of a field are characters of the tuple. -/
theorem StrSort.proj_chars {s : Slot} {ch : Char} : ∀ {c c' : StrSort},
    c.proj s = some c' → c'.chars ch = true → c.chars ch = true
  | .tuple x c rest, c', h, hc => by
    cases s with
    | piece before after => exact StrSort.projRest_chars (x := x) h hc
    | num | rest => simp [StrSort.proj] at h
  | .numTuple x pos y e, c', h, hc => by
    cases s <;> simp only [StrSort.proj, StrSort.projNum] at h
    · cases h
    all_goals
      split at h
      · simp only [Option.some.injEq] at h; subst h
        simp only [StrSort.chars, Bool.or_eq_true] at hc ⊢
        first | exact .inl hc | exact .inr hc
      · cases h
  | .union alts, c', h, hc => by
    simp only [StrSort.proj, Option.map_eq_some_iff] at h
    obtain ⟨bs, hbs, rfl⟩ := h
    simp only [StrSort.chars] at hc ⊢
    exact StrSort.projAll_chars hbs hc
  | .without c cs, c', h, hc | .only c cs, c', h, hc => by
    simp only [StrSort.proj, Option.map_eq_some_iff] at h
    obtain ⟨d, hd, rfl⟩ := h
    simp only [StrSort.chars, Bool.and_eq_true] at hc ⊢
    exact ⟨StrSort.proj_chars hd hc.1, hc.2⟩
  | .str, _, h, _ | .strPlus, _, h, _ | .lit _, _, h, _ | .num _, _, h, _ => by
    simp [StrSort.proj] at h

theorem StrSort.projRest_chars {after : Option Char} {ch : Char} :
    ∀ {rest : List (Char × Bool × String × StrSort)} {x : String} {c c' : StrSort} {before : List Char},
    StrSort.projRest after c rest before = some c' → c'.chars ch = true →
    (StrSort.tuple x c rest).chars ch = true
  | [], x, c, c', [], h, hc => by
    simp only [StrSort.projRest] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      rwa [StrSort.chars_tuple_nil]
    · simp at h
  | (δ, _, y, e) :: r, x, c, c', [], h, hc => by
    simp only [StrSort.projRest] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      simp [StrSort.chars_tuple_cons, hc]
    · simp at h
  | (δ, _, y, e) :: r, x, c, c', _ :: ds, h, hc => by
    simp only [StrSort.projRest] at h
    split at h
    · simp [StrSort.chars_tuple_cons,
        StrSort.projRest_chars (x := y) (Option.filter_eq_some_iff.mp h).1 hc]
    · simp at h
  | [], _, _, _, _ :: _, h, _ => by simp [StrSort.projRest] at h

theorem StrSort.projAll_chars {s : Slot} {ch : Char} : ∀ {alts bs : List StrSort},
    StrSort.projAll s alts = some bs →
    StrSort.charsAny bs ch = true → StrSort.charsAny alts ch = true
  | [], bs, h, hc => by cases h; exact hc
  | a :: r, bs, h, hc => by
    simp only [StrSort.projAll] at h
    split at h
    · rename_i b bs' hb hbs
      simp only [Option.some.injEq] at h; subst h
      simp only [StrSort.charsAny, Bool.or_eq_true] at hc ⊢
      exact hc.imp (StrSort.proj_chars hb) (StrSort.projAll_chars hbs)
    · simp at h
end

theorem appendAll_isSome {a b : Option (List Char)} :
    (appendAll a b).isSome = true ↔ a.isSome = true ∧ b.isSome = true := by
  cases a <;> cases b <;> simp [appendAll]

mutual
/-- A field of a sort with finitely many characters has finitely many. -/
theorem StrSort.proj_finite {s : Slot} : ∀ {c c' : StrSort}, c.proj s = some c' →
    c.charList.isSome = true → c'.charList.isSome = true
  | .tuple x c rest, c', h, hc => by
    cases s with
    | piece before after => exact StrSort.projRest_finite (x := x) h hc
    | num | rest => simp [StrSort.proj] at h
  | .numTuple x pos y e, c', h, hc => by
    simp only [StrSort.charList, appendAll_isSome] at hc
    cases s <;> simp only [StrSort.proj, StrSort.projNum] at h
    · cases h
    all_goals
      split at h
      · simp only [Option.some.injEq] at h; subst h
        first | exact hc.2 | rfl
      · cases h
  | .union alts, c', h, hc => by
    simp only [StrSort.proj, Option.map_eq_some_iff] at h
    obtain ⟨bs, hbs, rfl⟩ := h
    exact StrSort.projAll_finite hbs hc
  | .without c cs, c', h, hc => by
    simp only [StrSort.proj, Option.map_eq_some_iff] at h
    obtain ⟨d, hd, rfl⟩ := h
    simpa [StrSort.charList] using
      StrSort.proj_finite hd (by simpa [StrSort.charList] using hc)
  | .only c cs, c', h, _ => by
    simp only [StrSort.proj, Option.map_eq_some_iff] at h
    obtain ⟨d, _, rfl⟩ := h
    rfl
  | .str, _, h, _ | .strPlus, _, h, _ | .lit _, _, h, _ | .num _, _, h, _ => by
    simp [StrSort.proj] at h
theorem StrSort.projRest_finite {after : Option Char} :
    ∀ {rest : List (Char × Bool × String × StrSort)} {x : String} {c c' : StrSort} {before : List Char},
    StrSort.projRest after c rest before = some c' →
    (StrSort.tuple x c rest).charList.isSome = true → c'.charList.isSome = true
  | [], x, c, c', [], h, hc => by
    simp only [StrSort.charList, appendAll_isSome] at hc
    simp only [StrSort.projRest] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact hc.1
    · simp at h
  | (δ, _, y, e) :: r, x, c, c', [], h, hc => by
    simp only [StrSort.charList, appendAll_isSome] at hc
    simp only [StrSort.projRest] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact hc.1
    · simp at h
  | (δ, _, y, e) :: r, x, c, c', _ :: ds, h, hc => by
    simp only [StrSort.charList, StrSort.charListRest, appendAll_isSome] at hc
    simp only [StrSort.projRest] at h
    split at h
    · exact StrSort.projRest_finite (x := y) (Option.filter_eq_some_iff.mp h).1
        (by simpa only [StrSort.charList, appendAll_isSome] using hc.2.2)
    · simp at h
  | [], _, _, _, _ :: _, h, _ => by simp [StrSort.projRest] at h
theorem StrSort.projAll_finite {s : Slot} : ∀ {alts bs : List StrSort},
    StrSort.projAll s alts = some bs → (StrSort.charListAny alts).isSome = true →
    (StrSort.charListAny bs).isSome = true
  | [], bs, h, hc => by cases h; exact hc
  | a :: r, bs, h, hc => by
    simp only [StrSort.charListAny, appendAll_isSome] at hc
    simp only [StrSort.projAll] at h
    split at h
    · rename_i b bs' hb hbs
      simp only [Option.some.injEq] at h; subst h
      simp only [StrSort.charListAny, appendAll_isSome]
      exact ⟨StrSort.proj_finite hb hc.1, StrSort.projAll_finite hbs hc.2⟩
    · simp at h
end

/-- The empty string has the sort of every field after an optional delimiter. -/
theorem StrSort.projRest_empty {after : Option Char} :
    ∀ {r : List (Char × Bool × String × StrSort)} {e d : StrSort} {before : List Char},
    e.empty = true → (r.all fun f => f.2.1 && f.2.2.2.empty) = true →
    StrSort.projRest after e r before = some d → d.empty = true
  | [], _, _, [], he, _, h => by
    simp only [StrSort.projRest] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact he
    · simp at h
  | (_, _, _, _) :: _, _, _, [], he, _, h => by
    simp only [StrSort.projRest] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact he
    · simp at h
  | (_, _, _, _) :: _, _, _, _ :: _, _, hr, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hr
    simp only [StrSort.projRest] at h
    split at h
    · exact StrSort.projRest_empty hr.1.2 hr.2 (Option.filter_eq_some_iff.mp h).1
    · simp at h
  | [], _, _, _ :: _, _, _, h => by simp [StrSort.projRest] at h

/-- **Subsorts have the fields of their supersorts.** If the strings of `d` have a field, those of
a well-formed subsort `c` have a field at the same slot, and its sort is a subsort. So a formula about a field
of a variable of sort `d` still makes sense after the variable is replaced by one of sort `c`,
whatever the fields of `c` are called. -/
theorem StrSort.Le.proj {c d : StrSort} (h : c ≤ d) (hw : c.Wf) :
    ∀ {s : Slot} {d' : StrSort}, d.proj s = some d' → ∃ c', c.proj s = some c' ∧ c' ≤ d' := by
  induction h with
  | str | strPlus | lit | num => intro _ _ h; simp [StrSort.proj] at h
  | @field c d x y hle _ =>
    intro s d' h
    cases s with
    | num | rest => simp [StrSort.proj] at h
    | piece before after => ?_
    cases before with
    | cons _ _ => simp [StrSort.proj, StrSort.projRest] at h
    | nil =>
      simp only [StrSort.proj, StrSort.projRest] at h ⊢
      split at h
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨c, by simp [*], hle⟩
      · simp at h
  | @tuple o o' c₀ d₀ y c₁ r y' d₁ r' x δ x' ho hle₀ _ _ ih =>
    cases hw with | tuple _ _ hstop hw₁ => ?_
    have hδ : d₀.chars δ = false → c₀.chars δ = false := fun hd => by
      cases hc : c₀.chars δ
      · rfl
      · rw [StrSort.Le.chars hle₀ hc] at hd; cases hd
    intro s d' h
    cases s with
    | num | rest => simp [StrSort.proj] at h
    | piece before after => ?_
    cases before with
    | nil =>
      simp only [StrSort.proj, StrSort.projRest] at h ⊢
      split at h
      · rename_i ha
        simp only [Option.some.injEq] at h; subst h
        exact ⟨c₀, by simp [ha.1, hδ ha.2], hle₀⟩
      · simp at h
    | cons δ' ds =>
      simp only [StrSort.proj, StrSort.projRest] at h ⊢
      split at h
      · rename_i ha
        rw [ite_eq_left ⟨ha.1, hδ ha.2⟩]
        have h' := (Option.filter_eq_some_iff.mp h).1
        obtain ⟨c', hc', hle⟩ := ih hw₁ (s := .piece ds after) (d' := d')
          (by simpa only [StrSort.proj] using h')
        simp only [StrSort.proj] at hc'
        refine ⟨c', Option.filter_eq_some_iff.mpr ⟨hc', ?_⟩, hle⟩
        simp only [StrSort.mayStop, Bool.or_eq_true, Bool.and_eq_true] at hstop ⊢
        exact hstop.imp id fun hs => StrSort.projRest_empty hs.1 hs.2 hc'
      · simp at h
  | @numTuple pos' pos c d x y x' y' hpos hle _ =>
    intro s d' h
    cases s <;> simp only [StrSort.proj, StrSort.projNum] at h ⊢
    · cases h
    all_goals
      split at h
      · next he =>
        simp only [Option.some.injEq] at h; subst h
        simp only [hle.endsNum he, ite_true, Option.some.injEq, exists_eq_left']
        first
          | exact hle
          | exact .num (by cases pos' <;> simp_all [StrSort.numeric])
      · cases h
  | @unionL alts d _ ih =>
    intro s d' h
    have : ∀ l : List StrSort, (∀ a ∈ l, a ∈ alts) →
        ∃ bs, StrSort.projAll s l = some bs ∧ ∀ b ∈ bs, b ≤ d' := by
      intro l hl
      induction l with
      | nil => exact ⟨[], rfl, by simp⟩
      | cons a r ihr =>
        obtain ⟨b, hb, hle⟩ := ih a (hl a (List.mem_cons_self ..))
          (by cases hw with | union hw _ => exact hw a (hl a (List.mem_cons_self ..))) h
        obtain ⟨bs, hbs, hles⟩ := ihr fun a ha => hl a (List.mem_cons_of_mem _ ha)
        refine ⟨b :: bs, by simp [StrSort.projAll, hb, hbs], ?_⟩
        intro b' hb'
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact hle
        · exact hles _ hb'
    obtain ⟨bs, hbs, hles⟩ := this alts fun _ ha => ha
    exact ⟨.union bs, by simp [StrSort.proj, hbs], .unionL hles⟩
  | unionR ha _ ih =>
    intro s d' h
    simp only [StrSort.proj, Option.map_eq_some_iff] at h
    obtain ⟨bs, hbs, rfl⟩ := h
    obtain ⟨b, hb, hab⟩ := StrSort.projAll_mem hbs ha
    obtain ⟨c', hc', hle⟩ := ih hw hab
    exact ⟨c', hc', .unionR hb hle⟩
  | @onlyL _ _ cs _ ih =>
    intro s d' h
    obtain ⟨c', hc', hle⟩ := ih (by cases hw with | only hw => exact hw) h
    exact ⟨.only c' cs, by simp [StrSort.proj, hc'], .onlyL hle⟩
  | @onlyR c _ cs hle' hin ih =>
    intro s d' h
    simp only [StrSort.proj, Option.map_eq_some_iff] at h
    obtain ⟨d'', hd'', rfl⟩ := h
    obtain ⟨c', hc', hle⟩ := ih hw hd''
    have ⟨hf, hcs⟩ := StrSort.within_iff.mp hin
    exact ⟨c', hc', .onlyR hle (StrSort.within_iff.mpr
      ⟨StrSort.proj_finite hc' hf, fun ch hc => hcs ch (StrSort.proj_chars hc' hc)⟩)⟩
  | @withoutL _ _ cs _ ih =>
    intro s d' h
    obtain ⟨c', hc', hle⟩ := ih (by cases hw with | without hw => exact hw) h
    exact ⟨.without c' cs, by simp [StrSort.proj, hc'], .withoutL hle⟩
  | withoutR _ hcs ih =>
    intro s d' h
    simp only [StrSort.proj, Option.map_eq_some_iff] at h
    obtain ⟨d'', hd'', rfl⟩ := h
    obtain ⟨c', hc', hle⟩ := ih hw hd''
    refine ⟨c', hc', .withoutR hle fun ch hch => ?_⟩
    cases hc : c'.chars ch
    · rfl
    · rw [← hcs ch hch, StrSort.proj_chars hc' hc]

/-! Transitivity is by induction on the second derivation. Where it ends with a rule for the shape
of the middle sort (`C-Field`, `C-Tuple`, `C-NumTuple`, `C-UnionL`, `C-WithoutL`, `C-FromL`), the first derivation is
inverted by an inner induction: it ends with the matching rule for that shape on the right, or
with a rule for the shape of the subsort (`C-UnionL`, `C-WithoutL`, `C-FromL`), which the inner induction
pushes through. -/

private theorem StrSort.Le.trans_field {c d e : StrSort} {y y' : String}
    (h : c ≤ .tuple y d []) (ih : ∀ {c : StrSort}, c ≤ d → c ≤ e) : c ≤ .tuple y' e [] := by
  generalize hD : StrSort.tuple y d [] = D at h
  induction h with
  | field h' => cases hD; exact .field (ih h')
  | unionL _ ih' => exact .unionL fun a ha => ih' a ha hD
  | withoutL _ ih' => exact .withoutL (ih' hD)
  | onlyL _ ih' => exact .onlyL (ih' hD)
  | str | strPlus | num | lit | tuple | numTuple | unionR | withoutR | onlyR => cases hD

private theorem StrSort.Le.trans_tuple {c d₀ d₁ e₀ e₁ : StrSort} {x x' y y' : String} {δ : Char} {o o' : Bool}
    {r r' : List (Char × Bool × String × StrSort)} (h : c ≤ .tuple x d₀ ((δ, o, y, d₁) :: r))
    (ho : o = true → o' = true)
    (ih₀ : ∀ {c : StrSort}, c ≤ d₀ → c ≤ e₀)
    (ih₁ : ∀ {c : StrSort}, c ≤ .tuple y d₁ r → c ≤ .tuple y' e₁ r') :
    c ≤ .tuple x' e₀ ((δ, o', y', e₁) :: r') := by
  generalize hD : StrSort.tuple x d₀ ((δ, o, y, d₁) :: r) = D at h
  induction h with
  | tuple hp h₀ h₁ => cases hD; exact .tuple (ho ∘ hp) (ih₀ h₀) (ih₁ h₁)
  | unionL _ ih' => exact .unionL fun a ha => ih' a ha hD
  | withoutL _ ih' => exact .withoutL (ih' hD)
  | onlyL _ ih' => exact .onlyL (ih' hD)
  | str | strPlus | num | lit | field | numTuple | unionR | withoutR | onlyR => cases hD

private theorem StrSort.Le.trans_numTuple {c d e : StrSort} {x x' y y' : String} {p q : Bool}
    (h : c ≤ .numTuple x p y d) (hpq : q = true → p = true)
    (ih : ∀ {c : StrSort}, c ≤ d → c ≤ e) : c ≤ .numTuple x' q y' e := by
  generalize hD : StrSort.numTuple x p y d = D at h
  induction h with
  | numTuple hp h' => cases hD; exact .numTuple (hp ∘ hpq) (ih h')
  | unionL _ ih' => exact .unionL fun a ha => ih' a ha hD
  | withoutL _ ih' => exact .withoutL (ih' hD)
  | onlyL _ ih' => exact .onlyL (ih' hD)
  | str | strPlus | num | lit | field | tuple | unionR | withoutR | onlyR => cases hD

private theorem StrSort.Le.trans_union {c e : StrSort} {alts : List StrSort}
    (h : c ≤ .union alts) (ih : ∀ a ∈ alts, ∀ {c : StrSort}, c ≤ a → c ≤ e) : c ≤ e := by
  generalize hD : StrSort.union alts = D at h
  induction h with
  | unionR ha h' => cases hD; exact ih _ ha h'
  | unionL _ ih' => exact .unionL fun a ha => ih' a ha hD
  | withoutL _ ih' => exact .withoutL (ih' hD)
  | onlyL _ ih' => exact .onlyL (ih' hD)
  | str | strPlus | num | lit | field | tuple | numTuple | withoutR | onlyR => cases hD

private theorem StrSort.Le.trans_without {c d e : StrSort} {cs : List Char}
    (h : c ≤ .without d cs) (ih : ∀ {c : StrSort}, c ≤ d → c ≤ e) : c ≤ e := by
  generalize hD : StrSort.without d cs = D at h
  induction h with
  | withoutR h' => cases hD; exact ih h'
  | unionL _ ih' => exact .unionL fun a ha => ih' a ha hD
  | withoutL _ ih' => exact .withoutL (ih' hD)
  | onlyL _ ih' => exact .onlyL (ih' hD)
  | str | strPlus | num | lit | field | tuple | numTuple | unionR | onlyR => cases hD

private theorem StrSort.Le.trans_only {c d e : StrSort} {cs : List Char}
    (h : c ≤ .only d cs) (ih : ∀ {c : StrSort}, c ≤ d → c ≤ e) : c ≤ e := by
  generalize hD : StrSort.only d cs = D at h
  induction h with
  | onlyR h' => cases hD; exact ih h'
  | unionL _ ih' => exact .unionL fun a ha => ih' a ha hD
  | withoutL _ ih' => exact .withoutL (ih' hD)
  | onlyL _ ih' => exact .onlyL (ih' hD)
  | str | strPlus | num | lit | field | tuple | numTuple | unionR | withoutR => cases hD

theorem StrSort.Le.trans {c₁ c₂ c₃ : StrSort} (h₁ : c₁ ≤ c₂) (h₂ : c₂ ≤ c₃) : c₁ ≤ c₃ := by
  induction h₂ generalizing c₁ with
  | str => exact .str
  | strPlus h => exact .strPlus (h₁.nonempty h)
  | num h => exact .num (h₁.numeric h)
  | lit => exact h₁
  | field _ ih => exact trans_field h₁ ih
  | tuple ho _ _ ih₀ ih₁ => exact trans_tuple h₁ ho ih₀ ih₁
  | unionL _ ih => exact trans_union h₁ ih
  | unionR ha _ ih => exact .unionR ha (ih h₁)
  | numTuple hpq _ ih => exact trans_numTuple h₁ hpq ih
  | withoutL _ ih => exact trans_without h₁ ih
  | onlyL _ ih => exact trans_only h₁ ih
  | onlyR _ hw ih => exact .onlyR (ih h₁) (h₁.within hw)
  | withoutR _ hcs ih =>
    refine .withoutR (ih h₁) fun ch hch => ?_
    cases hc : StrSort.chars _ ch
    · rfl
    · have := h₁.chars hc; rw [hcs ch hch] at this; cases this

theorem IdxSort.Le.refl : ∀ (q : IdxSort), q ≤ q
  | .str c => .str (StrSort.Le.refl c)
  | .pred _ => .pred (Forall₂.refl fun c _ => StrSort.Le.refl c) (fun _ => Iff.rfl)
      fun _ => FunDep.derives_of_mem

theorem IdxSort.Le.trans {q₁ q₂ q₃ : IdxSort} (h₁ : q₁ ≤ q₂) (h₂ : q₂ ≤ q₃) : q₁ ≤ q₃ := by
  cases h₁ with
  | str h₁ => cases h₂ with | str h₂ => exact .str (h₁.trans h₂)
  | pred h₁ h₁' h₁'' =>
    cases h₂ with
    | pred h₂ h₂' h₂'' =>
      refine .pred (Forall₂.trans (R := (· ≤ ·)) (fun _ _ _ => StrSort.Le.trans) h₂ h₁)
        (fun α => (h₁' α).trans (h₂' α)) ?_
      exact fun fd hfd => FunDep.derives_trans h₁'' (h₂'' fd hfd)

theorem Kind.Le.refl : ∀ (κ : Kind), κ ≤ κ
  | .star => .star
  | .starPlus => .starPlus
  | .arrow κ ρ => .arrow (refl κ) (refl ρ)
  | .all _ q κ => .all (IdxSort.Le.refl q) (refl κ)
  | .imp _ κ => .imp (refl κ)

/-- Transitivity, by induction on the middle kind (the contravariant premise of `SK-Arrow` rules
out induction on either derivation). -/
theorem Kind.Le.trans : ∀ {κ₁ κ₂ κ₃ : Kind}, κ₁ ≤ κ₂ → κ₂ ≤ κ₃ → κ₁ ≤ κ₃
  | _, .star, _, h₁, h₂ => by cases h₁ <;> cases h₂ <;> constructor
  | _, .starPlus, _, h₁, h₂ => by cases h₁; cases h₂ <;> constructor
  | _, .arrow κ₂ ρ₂, _, h₁, h₂ => by
    cases h₁ with
    | arrow a₁ b₁ => cases h₂ with | arrow a₂ b₂ => exact .arrow (trans a₂ a₁) (trans b₁ b₂)
  | _, .all _ q₂ κ₂, _, h₁, h₂ => by
    cases h₁ with
    | all a₁ b₁ => cases h₂ with | all a₂ b₂ => exact .all (a₂.trans a₁) (trans b₁ b₂)
  | _, .imp _ κ₂, _, h₁, h₂ => by
    cases h₁ with
    | imp b₁ => cases h₂ with | imp b₂ => exact .imp (trans b₁ b₂)

instance : Std.Refl (α := Kind) (· ≤ ·) := ⟨Kind.Le.refl⟩
instance : Trans (α := Kind) (· ≤ ·) (· ≤ ·) (· ≤ ·) := ⟨Kind.Le.trans⟩

end SchemaTypes.Surface
