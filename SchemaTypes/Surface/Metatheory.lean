import SchemaTypes.Surface.Judgments

/-!
# Basic metatheory

Subsorting and subkinding are preorders. For predicate sorts this rests on derivation of
functional dependencies being a preorder (`FunDep.derives_of_mem`, `FunDep.derives_trans`).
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
  | .lit _ => .lit
  | .tuple x c rest => StrSort.Le.reflRest rest x c (StrSort.Le.refl c)
  | .union alts => .unionL fun a ha => .unionR ha (StrSort.Le.reflAll alts a ha)
  | .without c cs => .withoutR (.withoutL (StrSort.Le.refl c)) fun ch hch => by
      simp [StrSort.chars, hch]
theorem StrSort.Le.reflRest : ∀ (rest : List (Char × String × StrSort)) (x : String) (c : StrSort),
    c ≤ c → StrSort.tuple x c rest ≤ StrSort.tuple x c rest
  | [], _, _, hc => .field hc
  | (_, y, e) :: r, _, _, hc => .tuple hc (StrSort.Le.reflRest r y e (StrSort.Le.refl e))
theorem StrSort.Le.reflAll : ∀ (alts : List StrSort), ∀ a ∈ alts, a ≤ a
  | b :: r, a, ha => by
    cases ha with
    | head => exact StrSort.Le.refl b
    | tail _ ha => exact StrSort.Le.reflAll r a ha
end

/-- A subsort of a sort of nonempty strings is a sort of nonempty strings. -/
theorem StrSort.Le.nonempty {c d : StrSort} (h : c ≤ d) (hd : d.nonempty = true) :
    c.nonempty = true := by
  induction h with
  | str => simp [StrSort.nonempty] at hd
  | strPlus h => exact h
  | lit => exact hd
  | field _ ih => exact ih (by simpa [StrSort.nonempty] using hd)
  | tuple => rfl
  | unionL _ ih =>
    simp only [StrSort.nonempty, StrSort.nonemptyAll_eq, List.all_eq_true]
    exact fun a ha => ih a ha hd
  | unionR ha _ ih =>
    simp only [StrSort.nonempty, StrSort.nonemptyAll_eq, List.all_eq_true] at hd
    exact ih (hd _ ha)
  | withoutL _ ih => exact ih hd
  | withoutR _ _ ih => exact ih hd

/-- The characters of a subsort are characters of the sort. -/
theorem StrSort.Le.chars {c d : StrSort} (h : c ≤ d) {ch : Char} (hc : c.chars ch = true) :
    d.chars ch = true := by
  induction h with
  | str | strPlus => rfl
  | lit => exact hc
  | field _ ih =>
    rw [StrSort.chars_tuple_nil] at hc ⊢; exact ih hc
  | tuple _ _ ih₀ ih₁ =>
    rw [StrSort.chars_tuple_cons] at hc ⊢
    simp only [Bool.or_eq_true] at hc ⊢
    rcases hc with (hc | hc) | hc
    · exact Or.inl (Or.inl (ih₀ hc))
    · exact Or.inl (Or.inr hc)
    · exact Or.inr (ih₁ hc)
  | unionL _ ih =>
    simp only [StrSort.chars, StrSort.charsAny_eq, List.any_eq_true] at hc
    obtain ⟨a, ha, hc⟩ := hc
    exact ih a ha hc
  | unionR ha _ ih =>
    simp only [StrSort.chars, StrSort.charsAny_eq, List.any_eq_true]
    exact ⟨_, ha, ih hc⟩
  | withoutL _ ih =>
    simp only [StrSort.chars, Bool.and_eq_true] at hc
    exact ih hc.1
  | @withoutR _ _ cs _ hcs ih =>
    simp only [StrSort.chars, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨ih hc, ?_⟩
    cases hm : cs.contains ch
    · rfl
    · rw [hcs ch (List.contains_iff_mem.mp hm)] at hc; cases hc

/-! Transitivity is by induction on the second derivation. Where it ends with a rule for the shape
of the middle sort (`C-Field`, `C-Tuple`, `C-UnionL`, `C-WithoutL`), the first derivation is
inverted by an inner induction: it ends with the matching rule for that shape on the right, or
with a rule for the shape of the subsort (`C-UnionL`, `C-WithoutL`), which the inner induction
pushes through. -/

private theorem StrSort.Le.trans_field {c d e : StrSort} {y y' : String}
    (h : c ≤ .tuple y d []) (ih : ∀ {c : StrSort}, c ≤ d → c ≤ e) : c ≤ .tuple y' e [] := by
  generalize hD : StrSort.tuple y d [] = D at h
  induction h with
  | field h' => cases hD; exact .field (ih h')
  | unionL _ ih' => exact .unionL fun a ha => ih' a ha hD
  | withoutL _ ih' => exact .withoutL (ih' hD)
  | str | strPlus | lit | tuple | unionR | withoutR => cases hD

private theorem StrSort.Le.trans_tuple {c d₀ d₁ e₀ e₁ : StrSort} {x x' y y' : String} {δ : Char}
    {r r' : List (Char × String × StrSort)} (h : c ≤ .tuple x d₀ ((δ, y, d₁) :: r))
    (ih₀ : ∀ {c : StrSort}, c ≤ d₀ → c ≤ e₀)
    (ih₁ : ∀ {c : StrSort}, c ≤ .tuple y d₁ r → c ≤ .tuple y' e₁ r') :
    c ≤ .tuple x' e₀ ((δ, y', e₁) :: r') := by
  generalize hD : StrSort.tuple x d₀ ((δ, y, d₁) :: r) = D at h
  induction h with
  | tuple h₀ h₁ => cases hD; exact .tuple (ih₀ h₀) (ih₁ h₁)
  | unionL _ ih' => exact .unionL fun a ha => ih' a ha hD
  | withoutL _ ih' => exact .withoutL (ih' hD)
  | str | strPlus | lit | field | unionR | withoutR => cases hD

private theorem StrSort.Le.trans_union {c e : StrSort} {alts : List StrSort}
    (h : c ≤ .union alts) (ih : ∀ a ∈ alts, ∀ {c : StrSort}, c ≤ a → c ≤ e) : c ≤ e := by
  generalize hD : StrSort.union alts = D at h
  induction h with
  | unionR ha h' => cases hD; exact ih _ ha h'
  | unionL _ ih' => exact .unionL fun a ha => ih' a ha hD
  | withoutL _ ih' => exact .withoutL (ih' hD)
  | str | strPlus | lit | field | tuple | withoutR => cases hD

private theorem StrSort.Le.trans_without {c d e : StrSort} {cs : List Char}
    (h : c ≤ .without d cs) (ih : ∀ {c : StrSort}, c ≤ d → c ≤ e) : c ≤ e := by
  generalize hD : StrSort.without d cs = D at h
  induction h with
  | withoutR h' => cases hD; exact ih h'
  | unionL _ ih' => exact .unionL fun a ha => ih' a ha hD
  | withoutL _ ih' => exact .withoutL (ih' hD)
  | str | strPlus | lit | field | tuple | unionR => cases hD

theorem StrSort.Le.trans {c₁ c₂ c₃ : StrSort} (h₁ : c₁ ≤ c₂) (h₂ : c₂ ≤ c₃) : c₁ ≤ c₃ := by
  induction h₂ generalizing c₁ with
  | str => exact .str
  | strPlus h => exact .strPlus (h₁.nonempty h)
  | lit => exact h₁
  | field _ ih => exact trans_field h₁ ih
  | tuple _ _ ih₀ ih₁ => exact trans_tuple h₁ ih₀ ih₁
  | unionL _ ih => exact trans_union h₁ ih
  | unionR ha _ ih => exact .unionR ha (ih h₁)
  | withoutL _ ih => exact trans_without h₁ ih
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
