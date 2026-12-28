import SchemaTypes.Semantics.Types
import SchemaTypes.Surface.Judgments

/-!
# Semantics of string sorts

The meaning of a string sort is `StrSort.Matches` (on lists of characters) or `StrSort.Admits`
(on strings). This file proves that

* the syntactic approximations of `SchemaTypes.Surface.Sorts` are sound: `Matches.chars`,
  `Matches.nonempty`, `Matches.canon`, `Matches.first`, `Matches.must` and `Matches.disc`;
* subsorting is sound: `StrSort.Le.admits`;
* a well-formed tuple is *character-delimited*: each field ends at the first occurrence of the
  delimiter that follows it (`Wf.tuple_piece`), so a string of the tuple splits into its fields in
  exactly one way (`Wf.tuple_split_unique`), also if it stops before an optional field
  (`Wf.tuple_piece_opt`). The first field is what MUMPS computes with `$PIECE(s, δ, 1)`, and the rest
  is what follows the first `δ`. A field that is absent reads as the empty string (`proj_sound`);
* in a string of a well-formed `tuple +`, the number is what a unary `+` reads, and the other field is
  what follows it (`Wf.numTuple_split`);
* no string belongs to two alternatives of a well-formed union (`Wf.union_disjoint`), because they
  are apart (`StrSort.apart_sound`).
-/

namespace SchemaTypes.Surface

/-! ## Characters and nonemptiness -/

theorem StrSort.Matches.chars {c : StrSort} {l : List Char} (h : c.Matches l) {ch : Char}
    (hch : ch ∈ l) : c.chars ch = true := by
  induction h with
  | str | strPlus => rfl
  | lit hl =>
    subst hl
    simp [StrSort.chars, hch]
  | num h => exact isCanon_chars h ch hch
  | field _ ih => rw [StrSort.chars_tuple_nil]; exact ih hch
  | tuple _ _ hl ih₁ ih₂ =>
    subst hl
    rw [StrSort.chars_tuple_cons]
    simp only [List.mem_append, List.mem_cons] at hch
    simp only [Bool.or_eq_true, beq_iff_eq]
    rcases hch with hch | rfl | hch
    · exact Or.inl (Or.inl (ih₁ hch))
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (ih₂ hch)
  | stop _ ih => rw [StrSort.chars_tuple_cons]; simp [ih hch]
  | union ha _ ih =>
    simp only [StrSort.chars, StrSort.charsAny_eq, List.any_eq_true]
    exact ⟨_, ha, ih hch⟩
  | numTuple hn _ hl ih =>
    subst hl
    simp only [StrSort.chars, Bool.or_eq_true]
    exact (List.mem_append.mp hch).imp (isCanon_chars hn ch) ih
  | only _ hcs ih =>
    simp only [StrSort.chars, Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨ih hch, hcs ch hch⟩
  | @without _ _ cs _ hcs ih =>
    simp only [StrSort.chars, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨ih hch, ?_⟩
    cases hm : cs.contains ch
    · rfl
    · exact absurd hch (hcs ch (List.contains_iff_mem.mp hm))

theorem StrSort.Matches.nonempty {c : StrSort} {l : List Char} (h : c.Matches l)
    (hc : c.nonempty = true) : l ≠ [] := by
  induction h with
  | str => simp [StrSort.nonempty] at hc
  | strPlus h => exact h
  | @lit l s hl =>
    subst hl
    simp only [StrSort.nonempty, bne_iff_ne, ne_eq] at hc
    exact mt String.toList_eq_nil_iff.mp hc
  | num h => exact isCanon_nonempty h
  | field _ ih => exact ih hc
  | tuple _ _ hl => subst hl; simp
  | stop _ ih => exact ih (by simpa [StrSort.nonempty] using hc)
  | union ha _ ih =>
    simp only [StrSort.nonempty, StrSort.nonemptyAll_eq, List.all_eq_true] at hc
    exact ih (hc _ ha)
  | numTuple hn _ hl => subst hl; simp [isCanon_nonempty hn]
  | without _ _ ih | only _ _ ih => exact ih hc

/-- The strings of a numeric sort are canonical numbers. -/
theorem StrSort.Matches.canon {c : StrSort} {pos : Bool} {l : List Char} (h : c.Matches l)
    (hc : c.numeric pos = true) : isCanon pos l = true := by
  induction h with
  | str | strPlus | tuple | stop | numTuple => simp [StrSort.numeric] at hc
  | lit hl => subst hl; exact hc
  | @num q _ h =>
    refine isCanon_mono (q := q) ?_ h
    rintro rfl
    simpa only [StrSort.numeric, Bool.not_true, Bool.false_or] using hc
  | field _ ih => simp only [StrSort.numeric] at hc; exact ih hc
  | union ha _ ih =>
    simp only [StrSort.numeric, StrSort.numericAll_eq, List.all_eq_true] at hc
    exact ih (hc _ ha)
  | without _ _ ih | only _ _ ih => simp only [StrSort.numeric] at hc; exact ih hc

mutual
/-- `StrSort.empty` is sound. -/
theorem StrSort.empty_sound : ∀ {c : StrSort}, c.empty = true → c.Matches []
  | .str, _ => .str
  | .strPlus, h | .num _, h | .numTuple .., h => by simp [StrSort.empty] at h
  | .lit s, h => .lit (by simp only [StrSort.empty, beq_iff_eq] at h; simp [h])
  | .tuple _ c [], h => .field (StrSort.empty_sound (by simpa only [StrSort.empty] using h))
  | .tuple _ c ((_, o, _, _) :: _), h => by
    simp only [StrSort.empty, Bool.and_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    exact .stop (StrSort.empty_sound h)
  | .union alts, h => by
    obtain ⟨a, ha, h⟩ := StrSort.emptyAny_sound (alts := alts) h
    exact .union ha h
  | .without c _, h => .without (StrSort.empty_sound (c := c) h) (by simp)
  | .only c _, h => .only (StrSort.empty_sound (c := c) h) (by simp)
theorem StrSort.emptyAny_sound : ∀ {alts : List StrSort}, StrSort.emptyAny alts = true →
    ∃ a ∈ alts, a.Matches []
  | [], h => by simp [StrSort.emptyAny] at h
  | a :: r, h => by
    simp only [StrSort.emptyAny, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self, StrSort.empty_sound h⟩
    · obtain ⟨b, hb, h⟩ := StrSort.emptyAny_sound h
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
end

/-! ## First characters, and characters that always occur -/

theorem isCanonPrefix_head {pos : Bool} {ch : Char} {l : List Char} (h : isCanon pos l = true)
    (hh : l.head? = some ch) : isCanonPrefix pos [ch] = true := by
  cases l with
  | nil => simp at hh
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    exact isCanonPrefix_iff.mpr ⟨l, h⟩

theorem StrSort.Matches.first {c : StrSort} {l : List Char} (h : c.Matches l) {ch : Char}
    (hh : l.head? = some ch) : c.first ch = true := by
  induction h with
  | str | strPlus => rfl
  | lit hl => subst hl; simpa [StrSort.first] using hh
  | num h => exact isCanonPrefix_head h hh
  | field _ ih => simp only [StrSort.first]; exact ih hh
  | stop _ ih => simp [StrSort.first, ih hh]
  | @tuple c l₁ _ _ _ _ _ _ _ _ h₁ _ hl ih₁ _ =>
    subst hl
    simp only [StrSort.first, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
    cases l₁ with
    | nil =>
      refine .inr ⟨?_, by simpa [eq_comm] using hh⟩
      cases hn : c.nonempty
      · rfl
      · exact absurd rfl (h₁.nonempty hn)
    | cons a l => exact .inl (ih₁ (by simpa using hh))
  | @numTuple _ l₁ _ _ _ _ _ hn _ hl _ =>
    subst hl
    refine isCanonPrefix_head hn ?_
    cases l₁ with
    | nil => exact absurd rfl (isCanon_nonempty hn)
    | cons a l => simpa using hh
  | union ha _ ih =>
    simp only [StrSort.first, StrSort.firstAny_eq, List.any_eq_true]
    exact ⟨_, ha, ih hh⟩
  | @without _ _ cs _ hcs ih =>
    simp only [StrSort.first, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨ih hh, ?_⟩
    cases hm : cs.contains ch
    · rfl
    · exact absurd (List.mem_of_mem_head? hh) (hcs ch (List.contains_iff_mem.mp hm))
  | only _ hcs ih =>
    simp only [StrSort.first, Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨ih hh, hcs ch (List.mem_of_mem_head? hh)⟩

theorem StrSort.mem_mustAll {ch : Char} : ∀ {alts : List StrSort} {a : StrSort}, a ∈ alts →
    ch ∈ StrSort.mustAll alts → ch ∈ a.must
  | [_], _, ha, h => by rw [List.mem_singleton] at ha; subst ha; exact h
  | b :: b' :: r, a, ha, h => by
    simp only [StrSort.mustAll, List.mem_filter, List.contains_iff_mem] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact StrSort.mem_mustAll ha h.2

theorem StrSort.Matches.must {c : StrSort} {l : List Char} (h : c.Matches l) {ch : Char}
    (hc : ch ∈ c.must) : ch ∈ l := by
  induction h with
  | str | strPlus | num => simp [StrSort.must] at hc
  | lit hl => subst hl; exact hc
  | field _ ih => exact ih (by simpa [StrSort.must, StrSort.mustRest] using hc)
  | tuple _ _ hl ih₁ ih₂ =>
    subst hl
    simp only [StrSort.must, StrSort.mustRest, List.mem_append, List.mem_cons] at hc ih₂ ⊢
    refine hc.imp ih₁ fun hc => ?_
    split at hc
    · cases hc
    · simp only [List.mem_cons, List.mem_append] at hc; exact hc.imp id ih₂
  | stop _ ih => exact ih (by simpa [StrSort.must, StrSort.mustRest] using hc)
  | numTuple _ _ hl ih => subst hl; exact List.mem_append_right _ (ih hc)
  | union ha _ ih => exact ih (StrSort.mem_mustAll ha hc)
  | without _ _ ih | only _ _ ih => exact ih hc

/-- What follows the number of a well-formed `tuple +` does not continue the number. -/
theorem StrSort.Matches.head_stops {c : StrSort} {l : List Char} (h : c.Matches l)
    (hc : c.endsNum = true) : ∀ ch, l.head? = some ch → isNumMid ch = false := by
  intro ch hh
  have hf := h.first hh
  simp only [StrSort.endsNum, List.all_eq_true, Bool.not_eq_true'] at hc
  cases hm : isNumMid ch
  · rfl
  · have : ch ∈ numContinue := by
      simp only [isNumMid, Bool.or_eq_true, beq_iff_eq] at hm
      rcases hm with hm | rfl
      · have := isDigit_mem hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
      · decide
    rw [hc ch this] at hf; cases hf

/-! ## Discriminators -/

/-- The strings that a discriminator describes. -/
def Disc.Sat : Disc → List Char → Prop
  | .exact s, l => l = s
  | .startsWith p, l => p <+: l
  | .numeric pos, l => isCanon pos l = true
  | .numericThen pos d, l => ∃ l₁ l₂, isCanon pos l₁ = true ∧ l = l₁ ++ d :: l₂

theorem Disc.Sat.prefix {D : Disc} {l : List Char} (h : D.Sat l) : D.str <+: l := by
  cases D with
  | exact s => cases h; exact List.prefix_refl _
  | startsWith p => exact h
  | numeric _ | numericThen _ _ => exact List.nil_prefix

theorem Disc.sat_prepend {E : Disc} {s l : List Char} (h : E.Sat l) :
    (E.prepend s).Sat (s ++ l) := by
  cases E with
  | exact t => cases h; rfl
  | startsWith q => exact (List.prefix_append_right_inj s).mpr h
  | numeric _ | numericThen _ _ => exact List.prefix_append _ _

theorem Disc.sat_cat {D E : Disc} {l₁ l₂ : List Char} {δ : Char} (h₁ : D.Sat l₁) (h₂ : E.Sat l₂) :
    (D.cat δ E).Sat (l₁ ++ δ :: l₂) := by
  cases D with
  | exact s =>
    simp only [Disc.Sat] at h₁
    rw [h₁]
    simpa [Disc.cat] using Disc.sat_prepend (s := s ++ [δ]) h₂
  | startsWith p => exact h₁.trans (List.prefix_append _ _)
  | numeric pos => exact ⟨l₁, l₂, h₁, rfl⟩
  | numericThen pos d =>
    obtain ⟨m₁, m₂, hm, rfl⟩ := h₁
    exact ⟨m₁, m₂ ++ δ :: l₂, hm, by simp⟩

theorem lcp_prefix_left : ∀ (a b : List Char), lcp a b <+: a
  | [], _ => by simp [lcp]
  | _ :: _, [] => by simp [lcp]
  | x :: xs, y :: ys => by
    simp only [lcp]
    split
    · exact List.cons_prefix_cons.mpr ⟨rfl, lcp_prefix_left xs ys⟩
    · exact List.nil_prefix

theorem lcp_prefix_right : ∀ (a b : List Char), lcp a b <+: b
  | [], _ => by simp [lcp]
  | _ :: _, [] => by simp [lcp]
  | x :: xs, y :: ys => by
    simp only [lcp]
    split
    · next h => subst h; exact List.cons_prefix_cons.mpr ⟨rfl, lcp_prefix_right xs ys⟩
    · exact List.nil_prefix

theorem StrSort.discAny_prefix : ∀ {alts : List StrSort} {a : StrSort} {p : List Char},
    a ∈ alts → StrSort.discAny alts = some p → p <+: a.disc.str
  | b :: r, a, p, ha, h => by
    simp only [StrSort.discAny, Option.some.injEq] at h
    subst h
    cases ha with
    | head =>
      split
      · exact List.prefix_refl _
      · exact lcp_prefix_left _ _
    | tail _ ha =>
      split
      · next hr =>
        cases r with
        | nil => cases ha
        | cons => simp [StrSort.discAny] at hr
      · next q hr => exact (lcp_prefix_right _ _).trans (discAny_prefix ha hr)

theorem StrSort.Matches.disc {c : StrSort} {l : List Char} (h : c.Matches l) : c.disc.Sat l := by
  induction h with
  | str | strPlus => exact List.nil_prefix
  | lit hl => exact hl
  | num h => exact h
  | field _ ih => rw [StrSort.disc_tuple_nil]; exact ih
  | @tuple _ _ _ _ _ _ _ _ _ o _ _ hl ih₁ ih₂ =>
    subst hl
    cases o with
    | false => rw [StrSort.disc_tuple_cons]; exact Disc.sat_cat ih₁ ih₂
    | true =>
      rw [StrSort.disc_tuple_opt]
      exact ih₁.prefix.trans (List.prefix_append _ _)
  | stop _ ih => rw [StrSort.disc_tuple_opt]; exact ih.prefix
  | @union alts a l ha _ ih =>
    simp only [StrSort.disc, Disc.Sat]
    cases hd : StrSort.discAny alts with
    | none => exact List.nil_prefix
    | some p => exact (StrSort.discAny_prefix ha hd).trans ih.prefix
  | numTuple => exact List.nil_prefix
  | without _ _ ih | only _ _ ih => exact ih

/-- A string that begins with a prefix of no canonical number is not a canonical number. -/
theorem not_isCanon_of_prefix {pos : Bool} {p l : List Char} (hp : isCanonPrefix pos p = false)
    (h : p <+: l) : isCanon pos l = false := by
  obtain ⟨t, rfl⟩ := h
  cases hl : isCanon pos (p ++ t)
  · rfl
  · rw [isCanonPrefix_iff.mpr ⟨t, hl⟩] at hp; cases hp

theorem beginsCanonThen_of {pos : Bool} {d : Char} {l₁ l₂ : List Char}
    (h : isCanon pos l₁ = true) : beginsCanonThen pos d (l₁ ++ d :: l₂) = true := by
  simp only [beginsCanonThen, List.any_eq_true, List.mem_range]
  exact ⟨l₁.length, by simp, by simp [h]⟩

/-- A string that begins with a number and `d` does not begin with `p` if `p` neither begins with
them nor is the beginning of a number. -/
theorem numericThen_startsWith {pos : Bool} {d : Char} {p l : List Char}
    (h : (!beginsCanonThen pos d p && !isCanonPrefix pos p) = true)
    (hD : (Disc.numericThen pos d).Sat l) (hp : p <+: l) : False := by
  obtain ⟨l₁, l₂, hl, rfl⟩ := hD
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append l₁ (d :: l₂)) with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [isCanonPrefix_iff.mpr ⟨t, hl⟩] at h; cases h.2
  · rw [List.prefix_append_right_inj] at hp
    cases t with
    | nil => rw [isCanonPrefix_iff.mpr ⟨[], by simpa using hl⟩] at h; cases h.2
    | cons c t =>
      obtain ⟨rfl, -⟩ := List.cons_prefix_cons.mp hp
      rw [beginsCanonThen_of hl] at h; cases h.1

/-- A number followed by a character that numbers do not contain is not a number. -/
theorem numericThen_numeric {p q : Bool} {d : Char} {l : List Char} (h : (!isNumChar q d) = true)
    (hD : (Disc.numericThen p d).Sat l) (hE : isCanon q l = true) : False := by
  obtain ⟨l₁, l₂, -, rfl⟩ := hD
  simp [isCanon_chars hE d (by simp)] at h

theorem Disc.disjoint_sound {D E : Disc} {l : List Char} (h : D.disjoint E = true)
    (hD : D.Sat l) (hE : E.Sat l) : False := by
  cases D with
  | exact s =>
    cases E with
    | exact t =>
      simp only [Disc.disjoint, bne_iff_ne, ne_eq] at h
      exact h (hD.symm.trans hE)
    | startsWith p =>
      simp only [Disc.disjoint, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      cases hD
      rw [List.isPrefixOf_iff_prefix.mpr hE] at h; cases h
    | numeric pos =>
      cases hD
      simp only [Disc.Sat] at hE
      simp [Disc.disjoint, hE] at h
    | numericThen pos d =>
      cases hD
      obtain ⟨l₁, l₂, hl, rfl⟩ := hE
      simp [Disc.disjoint, beginsCanonThen_of hl] at h
  | startsWith p =>
    cases E with
    | exact s =>
      simp only [Disc.disjoint, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      cases hE
      rw [List.isPrefixOf_iff_prefix.mpr hD] at h; cases h
    | startsWith q =>
      simp only [Disc.disjoint, Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases List.prefix_or_prefix_of_prefix hD hE with hpq | hqp
      · rw [List.isPrefixOf_iff_prefix.mpr hpq] at h; cases h.1
      · rw [List.isPrefixOf_iff_prefix.mpr hqp] at h; cases h.2
    | numeric pos =>
      simp only [Disc.disjoint, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      simp [Disc.Sat, not_isCanon_of_prefix h hD] at hE
    | numericThen pos d => exact numericThen_startsWith h hE hD
  | numeric pos =>
    cases E with
    | exact s =>
      cases hE
      simp only [Disc.Sat] at hD
      simp [Disc.disjoint, hD] at h
    | startsWith p =>
      simp only [Disc.disjoint, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      simp [Disc.Sat, not_isCanon_of_prefix h hE] at hD
    | numeric _ => simp [Disc.disjoint] at h
    | numericThen _ d => exact numericThen_numeric h hE hD
  | numericThen pos d =>
    cases E with
    | exact s =>
      cases hE
      obtain ⟨l₁, l₂, hl, rfl⟩ := hD
      simp [Disc.disjoint, beginsCanonThen_of hl] at h
    | startsWith p => exact numericThen_startsWith h hD hE
    | numeric _ => exact numericThen_numeric h hD hE
    | numericThen _ _ => simp [Disc.disjoint] at h

/-- **No string belongs to two sorts that are apart.** -/
theorem StrSort.apart_sound {c d : StrSort} (h : c.apart d = true) {l : List Char}
    (hc : c.Matches l) (hd : d.Matches l) : False := by
  have byChar : ∀ {c d : StrSort}, c.apartByChar d = true → c.Matches l → d.Matches l → False := by
    intro c d h hc hd
    simp only [StrSort.apartByChar, List.any_eq_true, Bool.not_eq_true'] at h
    obtain ⟨ch, hm, hn⟩ := h
    rw [hd.chars (hc.must hm)] at hn; cases hn
  have byFirst : ∀ {c d : StrSort}, c.apartByFirst d = true → c.Matches l → d.Matches l →
      False := by
    intro c d h hc hd
    simp only [StrSort.apartByFirst, Bool.and_eq_true] at h
    obtain ⟨hne, h⟩ := h
    split at h
    · next cl hcl =>
      cases l with
      | nil => exact hc.nonempty hne rfl
      | cons a l =>
        have := List.all_eq_true.mp h a (StrSort.mem_firstList hcl (hc.first rfl))
        rw [hc.first rfl, hd.first rfl] at this; cases this
    · cases h
  simp only [StrSort.apart, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Disc.disjoint_sound h hc.disc hd.disc
  · exact byChar h hc hd
  · exact byChar h hd hc
  · exact byFirst h hc hd
  · exact byFirst h hd hc

/-! ## Subsorting is sound -/

theorem StrSort.Le.sound {c d : StrSort} (h : c ≤ d) {l : List Char} (hm : c.Matches l) :
    d.Matches l := by
  induction h generalizing l with
  | str => exact .str
  | strPlus h => exact .strPlus (hm.nonempty h)
  | num h => exact .num (hm.canon h)
  | lit => exact hm
  | field _ ih => cases hm with | field hm => exact .field (ih hm)
  | tuple ho _ _ ih₀ ih₁ =>
    cases hm with
    | tuple h₁ h₂ hl => exact .tuple (ih₀ h₁) (ih₁ h₂) hl
    | stop hm => cases ho rfl; exact .stop (ih₀ hm)
  | unionL _ ih => cases hm with | union ha hm => exact ih _ ha hm
  | unionR ha _ ih => exact .union ha (ih hm)
  | numTuple hpos _ ih =>
    cases hm with | numTuple hn hm hl => exact .numTuple (isCanon_mono hpos hn) (ih hm) hl
  | onlyL _ ih => cases hm with | only hm _ => exact ih hm
  | onlyR _ hw ih =>
    exact .only (ih hm) fun ch hl => (StrSort.within_iff.mp hw).2 ch (hm.chars hl)
  | withoutL _ ih => cases hm with | without hm _ => exact ih hm
  | withoutR _ hcs ih =>
    refine .without (ih hm) fun ch hch hl => ?_
    have := hm.chars hl
    rw [hcs ch hch] at this
    cases this

theorem StrSort.Le.admits {c d : StrSort} (h : c ≤ d) {s : String} (hs : c.Admits s) :
    d.Admits s :=
  h.sound hs

/-! ## Tuples are character-delimited -/

/-- A tuple with one field admits the strings of its field. -/
@[simp] theorem StrSort.matches_tuple_nil {x : String} {c : StrSort} {l : List Char} :
    (StrSort.tuple x c []).Matches l ↔ c.Matches l :=
  ⟨fun h => by cases h with | field h => exact h, .field⟩

theorem takeWhile_delim {δ : Char} : ∀ {l₁ : List Char} (l₂ : List Char), δ ∉ l₁ →
    (l₁ ++ δ :: l₂).takeWhile (· != δ) = l₁
  | [], _, _ => by simp
  | a :: l₁, l₂, h => by
    simp only [List.mem_cons, not_or] at h
    simp [Ne.symm h.1, takeWhile_delim l₂ h.2]

theorem dropWhile_delim {δ : Char} : ∀ {l₁ : List Char} (l₂ : List Char), δ ∉ l₁ →
    (l₁ ++ δ :: l₂).dropWhile (· != δ) = δ :: l₂
  | [], _, _ => by simp
  | a :: l₁, l₂, h => by
    simp only [List.mem_cons, not_or] at h
    simp [Ne.symm h.1, dropWhile_delim l₂ h.2]

theorem takeWhile_absent {δ : Char} {l : List Char} (h : δ ∉ l) : l.takeWhile (· != δ) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    simp [Ne.symm h.1, ih h.2]

theorem dropWhile_absent {δ : Char} {l : List Char} (h : δ ∉ l) : l.dropWhile (· != δ) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    simp [Ne.symm h.1, ih h.2]

/-- In a string of a well-formed tuple, the first field is everything before the first occurrence
of the delimiter that follows it (`$PIECE(s, δ, 1)` in MUMPS), and the rest of the tuple is
everything after it. Here the second field is not optional; see `Wf.tuple_piece_opt`. -/
theorem StrSort.Wf.tuple_piece {x y : String} {c e : StrSort} {δ : Char}
    {r : List (Char × Bool × String × StrSort)} (hw : (StrSort.tuple x c ((δ, false, y, e) :: r)).Wf)
    {l : List Char} (hm : (StrSort.tuple x c ((δ, false, y, e) :: r)).Matches l) :
    c.Matches (l.takeWhile (· != δ)) ∧
      (StrSort.tuple y e r).Matches (l.dropWhile (· != δ)).tail := by
  cases hw with
  | tuple _ hδ _ _ =>
    cases hm with
    | tuple h₁ h₂ hl =>
      subst hl
      have hn : δ ∉ _ := fun hin => by rw [h₁.chars hin] at hδ; cases hδ
      rw [takeWhile_delim _ hn, dropWhile_delim _ hn]
      exact ⟨h₁, h₂⟩

/-- As `Wf.tuple_piece`, for an optional second field: if the delimiter does not occur, the string is
the first field, and otherwise the rest of the tuple is what follows the delimiter. So a string is
read in only one way, whether or not it stops early. -/
theorem StrSort.Wf.tuple_piece_opt {x y : String} {c e : StrSort} {δ : Char}
    {r : List (Char × Bool × String × StrSort)} (hw : (StrSort.tuple x c ((δ, true, y, e) :: r)).Wf)
    {l : List Char} (hm : (StrSort.tuple x c ((δ, true, y, e) :: r)).Matches l) :
    c.Matches (l.takeWhile (· != δ)) ∧
      (δ ∈ l → (StrSort.tuple y e r).Matches (l.dropWhile (· != δ)).tail) := by
  cases hw with
  | tuple _ hδ _ _ =>
    cases hm with
    | tuple h₁ h₂ hl =>
      subst hl
      have hn : δ ∉ _ := fun hin => by rw [h₁.chars hin] at hδ; cases hδ
      rw [takeWhile_delim _ hn, dropWhile_delim _ hn]
      exact ⟨h₁, fun _ => h₂⟩
    | stop h =>
      have hn : δ ∉ l := fun hin => by rw [h.chars hin] at hδ; cases hδ
      rw [takeWhile_absent hn]
      exact ⟨h, fun hin => absurd hin hn⟩

/-- A string of a well-formed tuple splits into its first field and the rest in only one way. -/
theorem StrSort.Wf.tuple_split_unique {x y : String} {c e : StrSort} {δ : Char} {o : Bool}
    {r : List (Char × Bool × String × StrSort)} (hw : (StrSort.tuple x c ((δ, o, y, e) :: r)).Wf)
    {l₁ l₂ m₁ m₂ : List Char} (hl : c.Matches l₁) (hm : c.Matches m₁)
    (h : l₁ ++ δ :: l₂ = m₁ ++ δ :: m₂) : l₁ = m₁ ∧ l₂ = m₂ := by
  cases hw with
  | tuple _ hδ _ _ =>
    have hl' : δ ∉ l₁ := fun hin => by rw [hl.chars hin] at hδ; cases hδ
    have hm' : δ ∉ m₁ := fun hin => by rw [hm.chars hin] at hδ; cases hδ
    have h₁ := takeWhile_delim l₂ hl'
    have h₂ := dropWhile_delim l₂ hl'
    rw [h, takeWhile_delim m₂ hm'] at h₁
    rw [h, dropWhile_delim m₂ hm'] at h₂
    exact ⟨h₁.symm, (List.cons.inj h₂).2.symm⟩

/-- In a string of a well-formed `tuple +`, the number is what a unary `+` reads, and the other field
is what follows it. So the string splits in only one way. -/
theorem StrSort.Wf.numTuple_split {x y : String} {pos : Bool} {c : StrSort}
    (hw : (StrSort.numTuple x pos y c).Wf) {l : List Char}
    (hm : (StrSort.numTuple x pos y c).Matches l) :
    isCanon pos (numHead l) = true ∧ c.Matches (numRest l) := by
  cases hw with
  | numTuple _ he =>
    cases hm with
    | numTuple hn hm hl =>
      subst hl
      rw [numHead_append hn (hm.head_stops he), numRest_append hn (hm.head_stops he)]
      exact ⟨hn, hm⟩

/-! ## Fields of tuples -/

theorem skipPast_sublist : ∀ (ds l : List Char), (skipPast ds l).Sublist l
  | [], l => List.Sublist.refl l
  | _ :: ds, _ =>
    (skipPast_sublist ds _).trans ((List.tail_sublist _).trans (List.dropWhile_sublist _))

theorem upTo_sublist : ∀ (a : Option Char) (l : List Char), (upTo a l).Sublist l
  | none, l => List.Sublist.refl l
  | some _, _ => List.takeWhile_sublist _

theorem Slot.read_sublist : ∀ (f : Slot) (l : List Char), (f.read l).Sublist l
  | .piece _ _, _ => (upTo_sublist _ _).trans (skipPast_sublist _ _)
  | .num, l => numHead_sublist l
  | .rest, l => numRest_sublist l

theorem skipPast_nil : ∀ ds : List Char, skipPast ds [] = []
  | [] => rfl
  | _ :: ds => by simp [skipPast, skipPast_nil ds]

/-- In a string of a tuple, the field at a slot is what `projStr` reads. An absent field reads as the
empty string. -/
theorem StrSort.projRest_sound {after : Option Char} : ∀ {rest : List (Char × Bool × String × StrSort)}
    {x : String} {c d : StrSort} {before l : List Char},
    StrSort.projRest after c rest before = some d → (StrSort.tuple x c rest).Matches l →
    d.Matches (upTo after (skipPast before l))
  | [], x, c, d, [], l, h, hm => by
    simp only [StrSort.projRest] at h
    split at h
    · rename_i ha; subst ha
      simp only [Option.some.injEq] at h; subst h
      exact StrSort.matches_tuple_nil.mp hm
    · simp at h
  | (δ, _, _) :: _, _, c, d, [], _, h, hm => by
    simp only [StrSort.projRest] at h
    split at h
    · rename_i ha
      obtain ⟨rfl, hδ⟩ := ha
      simp only [Option.some.injEq] at h; subst h
      cases hm with
      | tuple h₁ h₂ hl =>
        subst hl
        have hn : δ ∉ _ := fun hin => by rw [h₁.chars hin] at hδ; cases hδ
        simp only [skipPast, upTo]
        rw [takeWhile_delim _ hn]; exact h₁
      | stop hm =>
        have hn : δ ∉ _ := fun hin => by rw [hm.chars hin] at hδ; cases hδ
        simp only [skipPast, upTo]
        rw [takeWhile_absent hn]; exact hm
    · simp at h
  | (δ, _, y, e) :: r, x, c, d, δ' :: ds, l, h, hm => by
    simp only [StrSort.projRest] at h
    split at h
    · rename_i ha
      obtain ⟨rfl, hδ⟩ := ha
      obtain ⟨h, he⟩ := Option.filter_eq_some_iff.mp h
      cases hm with
      | tuple h₁ h₂ hl =>
        subst hl
        have hn : δ' ∉ _ := fun hin => by rw [h₁.chars hin] at hδ; cases hδ
        simp only [skipPast]
        rw [dropWhile_delim _ hn]
        exact StrSort.projRest_sound h h₂
      | stop hm =>
        have hn : δ' ∉ _ := fun hin => by rw [hm.chars hin] at hδ; cases hδ
        simp only [skipPast]
        rw [dropWhile_absent hn, List.tail_nil, skipPast_nil]
        have : upTo after [] = [] := by cases after <;> rfl
        rw [this]
        exact StrSort.empty_sound (by simpa using he)
    · simp at h
  | [], _, _, _, _ :: _, _, h, _ => by simp [StrSort.projRest] at h

/-- **Projection is sound.** The field at a slot of a string of sort `c` has the sort that
`StrSort.proj` gives it. -/
theorem StrSort.proj_sound {f : Slot} {c d : StrSort}
    {l : List Char} (h : c.proj f = some d) (hm : c.Matches l) : d.Matches (f.read l) := by
  induction hm generalizing d with
  | str | strPlus | lit | num => simp [StrSort.proj] at h
  | numTuple hn hm hl =>
    subst hl
    cases f <;> simp only [StrSort.proj, StrSort.projNum] at h
    · cases h
    all_goals
      split at h
      · next he =>
        simp only [Option.some.injEq] at h; subst h
        first
          | exact .num (by rw [Slot.read, numHead_append hn (hm.head_stops he)]; exact hn)
          | rw [Slot.read, numRest_append hn (hm.head_stops he)]; exact hm
      · cases h
  | field hm =>
    cases f with
    | num | rest => simp [StrSort.proj] at h
    | piece before after => ?_
    exact StrSort.projRest_sound (x := "") (by simpa only [StrSort.proj] using h) (.field hm)
  | stop h₁ =>
    cases f with
    | num | rest => simp [StrSort.proj] at h
    | piece before after => ?_
    exact StrSort.projRest_sound (x := "") (by simpa only [StrSort.proj] using h) (.stop h₁)
  | tuple h₁ h₂ hl =>
    cases f with
    | num | rest => simp [StrSort.proj] at h
    | piece before after => ?_
    exact StrSort.projRest_sound (x := "") (by simpa only [StrSort.proj] using h) (.tuple h₁ h₂ hl)
  | union ha _ ih =>
    simp only [StrSort.proj, Option.map_eq_some_iff] at h
    obtain ⟨bs, hbs, rfl⟩ := h
    obtain ⟨b, hb, hab⟩ := StrSort.projAll_mem hbs ha
    exact .union hb (ih hab)
  | without _ hcs ih =>
    simp only [StrSort.proj, Option.map_eq_some_iff] at h
    obtain ⟨d', hd', rfl⟩ := h
    exact .without (ih hd') fun ch hch hin =>
      hcs ch hch ((Slot.read_sublist f _).subset hin)
  | only _ hcs ih =>
    simp only [StrSort.proj, Option.map_eq_some_iff] at h
    obtain ⟨d', hd', rfl⟩ := h
    exact .only (ih hd') fun ch hin => hcs ch ((Slot.read_sublist f _).subset hin)

theorem StrSort.proj_admits_slot {f : Slot} {c d : StrSort} {s : String} (h : c.proj f = some d)
    (hs : c.Admits s) : d.Admits (f.str s) := by
  simpa [StrSort.Admits, Slot.str] using StrSort.proj_sound h hs

theorem StrSort.proj_admits {before : List Char} {after : Option Char} {c d : StrSort}
    {s : String} (h : c.proj (.piece before after) = some d) (hs : c.Admits s) :
    d.Admits (projStr before after s) :=
  StrSort.proj_admits_slot h hs

/-! ## The alternatives of a union are disjoint -/

/-- No string belongs to two alternatives of a well-formed union. -/
theorem StrSort.Wf.union_disjoint {alts : List StrSort} (hw : (StrSort.union alts).Wf) :
    alts.Pairwise (fun a b => ∀ l, a.Matches l → b.Matches l → False) := by
  cases hw with
  | union _ hd => exact hd.imp fun h l ha hb => StrSort.apart_sound h ha hb

/-! ## Exactly one branch of a `case` applies -/

/-- Some branch applies: the branches cover the sort of the string. -/
theorem StrSort.Le.branch {α : Type} {c : StrSort} {bs : List (Branch α)} {s : String}
    (h : c ≤ Branch.sort bs) (hs : c.Admits s) : ∃ b ∈ bs, b.c.Admits s := by
  cases h.admits hs with
  | union ha hm =>
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact ⟨b, hb, hm⟩

/-- A string of a sort belongs to one of its alternatives. -/
theorem StrSort.Matches.alternative {l : List Char} : ∀ {c : StrSort}, c.Matches l →
    ∃ a ∈ c.alternatives, a.Matches l
  | .union _, .union ha h => ⟨_, ha, h⟩
  | .without _ _, .without h hcs => by
    obtain ⟨a, ha, h⟩ := h.alternative
    exact ⟨.without a _, List.mem_map_of_mem ha, .without h hcs⟩
  | .only _ _, .only h hcs => by
    obtain ⟨a, ha, h⟩ := h.alternative
    exact ⟨.only a _, List.mem_map_of_mem ha, .only h hcs⟩
  | .str, h | .strPlus, h | .lit _, h | .num _, h | .tuple .., h | .numTuple .., h =>
    ⟨_, List.mem_singleton_self _, h⟩

/-- No string belongs to two separate sorts. -/
theorem StrSort.separate_sound {c d : StrSort} (h : c.separate d = true) {l : List Char}
    (hc : c.Matches l) (hd : d.Matches l) : False := by
  obtain ⟨a, ha, hal⟩ := hc.alternative
  obtain ⟨b, hb, hbl⟩ := hd.alternative
  simp only [StrSort.separate, List.all_eq_true] at h
  exact StrSort.apart_sound (h a ha b hb) hal hbl

/-- At most one branch applies: their sorts are disjoint. -/
theorem Branch.unique {α : Type} {bs : List (Branch α)} {s : String}
    (hd : (bs.map (·.c)).Pairwise (fun c d => c.separate d = true)) {b b' : Branch α}
    (hb : b ∈ bs) (hb' : b' ∈ bs) (hs : b.c.Admits s) (hs' : b'.c.Admits s) : b = b' := by
  rw [List.pairwise_map] at hd
  induction hd with
  | nil => cases hb
  | cons h _ ih =>
    rcases List.mem_cons.mp hb with rfl | h₁ <;> rcases List.mem_cons.mp hb' with rfl | h₂
    · rfl
    · exact (StrSort.separate_sound (h _ h₂) hs hs').elim
    · exact (StrSort.separate_sound (h _ h₁) hs' hs).elim
    · exact ih h₁ h₂

/-- **A `case` means its one branch that applies.** -/
theorem Clause.holds_case {ρ : Interp} {η : Env} {e : Atom} {s : String} {bs : List (Branch Clause)}
    {b : Branch Clause} (he : e.val ρ η = some (.str s))
    (hd : (bs.map (·.c)).Pairwise (fun c d => c.separate d = true)) (hb : b ∈ bs)
    (hs : b.c.Admits s) :
    (Clause.cases e bs).Holds ρ η ↔ ∀ ψ ∈ b.body, ψ.Holds ρ (.str s :: η) := by
  simp only [Clause.Holds, he, Clause.holdBranches_iff]
  exact ⟨fun h => h b hb hs, fun h b' hb' hs' => Branch.unique hd hb hb' hs hs' ▸ h⟩

end SchemaTypes.Surface
