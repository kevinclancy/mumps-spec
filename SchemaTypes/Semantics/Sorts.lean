import SchemaTypes.Semantics.Types
import SchemaTypes.Surface.Judgments

/-!
# Semantics of string sorts

The meaning of a string sort is `StrSort.Matches` (on lists of characters) or `StrSort.Admits`
(on strings). This file proves that

* the syntactic approximations of `SchemaTypes.Surface.Sorts` are sound: `Matches.chars`,
  `Matches.nonempty` and `Matches.disc`;
* subsorting is sound: `StrSort.Le.admits`;
* a well-formed tuple is *character-delimited*: each field ends at the first occurrence of the
  delimiter that follows it (`Wf.tuple_piece`), so a string of the tuple splits into its fields in
  exactly one way (`Wf.tuple_split_unique`). The first field is what MUMPS computes with
  `$PIECE(s, δ, 1)`, and the rest is what follows the first `δ`;
* a well-formed union is *prefix-discriminated*: no string belongs to two of its alternatives
  (`Wf.union_disjoint`), because their discriminators are disjoint.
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
  | union ha _ ih =>
    simp only [StrSort.chars, StrSort.charsAny_eq, List.any_eq_true]
    exact ⟨_, ha, ih hch⟩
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
  | field _ ih => exact ih hc
  | tuple _ _ hl => subst hl; simp
  | union ha _ ih =>
    simp only [StrSort.nonempty, StrSort.nonemptyAll_eq, List.all_eq_true] at hc
    exact ih (hc _ ha)
  | without _ _ ih => exact ih hc

/-! ## Discriminators -/

/-- The strings that a discriminator describes. -/
def Disc.Sat : Disc → List Char → Prop
  | .exact s, l => l = s
  | .startsWith p, l => p <+: l

theorem Disc.Sat.prefix {D : Disc} {l : List Char} (h : D.Sat l) : D.str <+: l := by
  cases D with
  | exact s => cases h; exact List.prefix_refl _
  | startsWith p => exact h

theorem Disc.sat_prepend {E : Disc} {s l : List Char} (h : E.Sat l) :
    (E.prepend s).Sat (s ++ l) := by
  cases E with
  | exact t => cases h; rfl
  | startsWith q => exact (List.prefix_append_right_inj s).mpr h

theorem Disc.sat_cat {D E : Disc} {l₁ l₂ : List Char} {δ : Char} (h₁ : D.Sat l₁) (h₂ : E.Sat l₂) :
    (D.cat δ E).Sat (l₁ ++ δ :: l₂) := by
  cases D with
  | exact s =>
    simp only [Disc.Sat] at h₁
    rw [h₁]
    simpa [Disc.cat] using Disc.sat_prepend (s := s ++ [δ]) h₂
  | startsWith p => exact h₁.trans (List.prefix_append _ _)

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
  | field _ ih => rw [StrSort.disc_tuple_nil]; exact ih
  | tuple _ _ hl ih₁ ih₂ => subst hl; rw [StrSort.disc_tuple_cons]; exact Disc.sat_cat ih₁ ih₂
  | @union alts a l ha _ ih =>
    simp only [StrSort.disc, Disc.Sat]
    cases hd : StrSort.discAny alts with
    | none => exact List.nil_prefix
    | some p => exact (StrSort.discAny_prefix ha hd).trans ih.prefix
  | without _ _ ih => exact ih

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

/-! ## Subsorting is sound -/

theorem StrSort.Le.sound {c d : StrSort} (h : c ≤ d) {l : List Char} (hm : c.Matches l) :
    d.Matches l := by
  induction h generalizing l with
  | str => exact .str
  | strPlus h => exact .strPlus (hm.nonempty h)
  | lit => exact hm
  | field _ ih => cases hm with | field hm => exact .field (ih hm)
  | tuple _ _ ih₀ ih₁ => cases hm with | tuple h₁ h₂ hl => exact .tuple (ih₀ h₁) (ih₁ h₂) hl
  | unionL _ ih => cases hm with | union ha hm => exact ih _ ha hm
  | unionR ha _ ih => exact .union ha (ih hm)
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

/-- In a string of a well-formed tuple, the first field is everything before the first occurrence
of the delimiter that follows it (`$PIECE(s, δ, 1)` in MUMPS), and the rest of the tuple is
everything after it. -/
theorem StrSort.Wf.tuple_piece {x y : String} {c e : StrSort} {δ : Char}
    {r : List (Char × String × StrSort)} (hw : (StrSort.tuple x c ((δ, y, e) :: r)).Wf)
    {l : List Char} (hm : (StrSort.tuple x c ((δ, y, e) :: r)).Matches l) :
    c.Matches (l.takeWhile (· != δ)) ∧
      (StrSort.tuple y e r).Matches (l.dropWhile (· != δ)).tail := by
  cases hw with
  | tuple _ hδ _ =>
    cases hm with
    | tuple h₁ h₂ hl =>
      subst hl
      have hn : δ ∉ _ := fun hin => by rw [h₁.chars hin] at hδ; cases hδ
      rw [takeWhile_delim _ hn, dropWhile_delim _ hn]
      exact ⟨h₁, h₂⟩

/-- A string of a well-formed tuple splits into its first field and the rest in only one way. -/
theorem StrSort.Wf.tuple_split_unique {x y : String} {c e : StrSort} {δ : Char}
    {r : List (Char × String × StrSort)} (hw : (StrSort.tuple x c ((δ, y, e) :: r)).Wf)
    {l₁ l₂ m₁ m₂ : List Char} (hl : c.Matches l₁) (hm : c.Matches m₁)
    (h : l₁ ++ δ :: l₂ = m₁ ++ δ :: m₂) : l₁ = m₁ ∧ l₂ = m₂ := by
  cases hw with
  | tuple _ hδ _ =>
    have hl' : δ ∉ l₁ := fun hin => by rw [hl.chars hin] at hδ; cases hδ
    have hm' : δ ∉ m₁ := fun hin => by rw [hm.chars hin] at hδ; cases hδ
    have h₁ := takeWhile_delim l₂ hl'
    have h₂ := dropWhile_delim l₂ hl'
    rw [h, takeWhile_delim m₂ hm'] at h₁
    rw [h, dropWhile_delim m₂ hm'] at h₂
    exact ⟨h₁.symm, (List.cons.inj h₂).2.symm⟩

/-! ## Unions are prefix-discriminated -/

/-- No string belongs to two alternatives of a well-formed union. -/
theorem StrSort.Wf.union_disjoint {alts : List StrSort} (hw : (StrSort.union alts).Wf) :
    alts.Pairwise (fun a b => ∀ l, a.Matches l → b.Matches l → False) := by
  cases hw with
  | union _ hd => exact hd.imp fun h l ha hb => Disc.disjoint_sound h ha.disc hb.disc

end SchemaTypes.Surface
