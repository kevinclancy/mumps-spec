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

mutual
/-- A sort of canonical numbers is a sort of nonempty strings. -/
theorem StrSort.numeric_nonempty {pos : Bool} : ∀ (c : StrSort), c.numeric pos = true →
    c.nonempty = true
  | .str, h | .strPlus, h | .tuple _ _ (_ :: _), h => by simp [StrSort.numeric] at h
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
  | .without c _, h => by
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
  | .str, h, _ | .strPlus, h, _ | .tuple _ _ (_ :: _), h, _ => by simp [StrSort.numeric] at h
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
  | .without c _, h, hc => by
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
  | .str, h | .strPlus, h | .tuple _ _ (_ :: _), h => by simp [StrSort.numeric] at h
  | .lit s, h => by
    simp only [StrSort.numeric] at h ⊢
    exact isCanon_mono hpq h
  | .num r, h => by
    simp only [StrSort.numeric] at h ⊢
    cases p with
    | false => rfl
    | true => rw [hpq rfl] at h; exact h
  | .tuple _ c [], h | .without c _, h => by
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

/-- A subsort of a sort of canonical numbers is a sort of canonical numbers. -/
theorem StrSort.Le.numeric {c d : StrSort} {pos : Bool} (h : c ≤ d) (hd : d.numeric pos = true) :
    c.numeric pos = true := by
  induction h with
  | str | strPlus | tuple => simp [StrSort.numeric] at hd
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
  | withoutL _ ih => simp only [StrSort.numeric]; exact ih hd
  | withoutR _ _ ih => simp only [StrSort.numeric] at hd; exact ih hd

/-- A subsort of a sort of nonempty strings is a sort of nonempty strings. -/
theorem StrSort.Le.nonempty {c d : StrSort} (h : c ≤ d) (hd : d.nonempty = true) :
    c.nonempty = true := by
  induction h with
  | str => simp [StrSort.nonempty] at hd
  | strPlus h => exact h
  | num h => exact StrSort.numeric_nonempty _ h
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
  | num h => exact StrSort.numeric_chars _ h hc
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

mutual
/-- The characters of a field are characters of the tuple. -/
theorem StrSort.proj_chars {after : Option Char} {ch : Char} : ∀ {c c' : StrSort}
    {before : List Char}, c.proj before after = some c' → c'.chars ch = true → c.chars ch = true
  | .tuple x c rest, c', before, h, hc => StrSort.projRest_chars (x := x) h hc
  | .union alts, c', before, h, hc => by
    simp only [StrSort.proj, Option.map_eq_some_iff] at h
    obtain ⟨bs, hbs, rfl⟩ := h
    simp only [StrSort.chars] at hc ⊢
    exact StrSort.projAll_chars hbs hc
  | .without c cs, c', before, h, hc => by
    simp only [StrSort.proj, Option.map_eq_some_iff] at h
    obtain ⟨d, hd, rfl⟩ := h
    simp only [StrSort.chars, Bool.and_eq_true] at hc ⊢
    exact ⟨StrSort.proj_chars hd hc.1, hc.2⟩
  | .str, _, _, h, _ | .strPlus, _, _, h, _ | .lit _, _, _, h, _ | .num _, _, _, h, _ => by
    simp [StrSort.proj] at h

theorem StrSort.projRest_chars {after : Option Char} {ch : Char} :
    ∀ {rest : List (Char × String × StrSort)} {x : String} {c c' : StrSort} {before : List Char},
    StrSort.projRest after c rest before = some c' → c'.chars ch = true →
    (StrSort.tuple x c rest).chars ch = true
  | [], x, c, c', [], h, hc => by
    simp only [StrSort.projRest] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      rwa [StrSort.chars_tuple_nil]
    · simp at h
  | (δ, y, e) :: r, x, c, c', [], h, hc => by
    simp only [StrSort.projRest] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      simp [StrSort.chars_tuple_cons, hc]
    · simp at h
  | (δ, y, e) :: r, x, c, c', _ :: ds, h, hc => by
    simp only [StrSort.projRest] at h
    split at h
    · simp [StrSort.chars_tuple_cons, StrSort.projRest_chars (x := y) h hc]
    · simp at h
  | [], _, _, _, _ :: _, h, _ => by simp [StrSort.projRest] at h

theorem StrSort.projAll_chars {after : Option Char} {ch : Char} : ∀ {alts bs : List StrSort}
    {before : List Char}, StrSort.projAll before after alts = some bs →
    StrSort.charsAny bs ch = true → StrSort.charsAny alts ch = true
  | [], bs, _, h, hc => by cases h; exact hc
  | a :: r, bs, _, h, hc => by
    simp only [StrSort.projAll] at h
    split at h
    · rename_i b bs' hb hbs
      simp only [Option.some.injEq] at h; subst h
      simp only [StrSort.charsAny, Bool.or_eq_true] at hc ⊢
      exact hc.imp (StrSort.proj_chars hb) (StrSort.projAll_chars hbs)
    · simp at h
end

/-- **Subsorts have the fields of their supersorts.** If the strings of `d` have a field, those of
a subsort `c` have a field at the same slot, and its sort is a subsort. So a formula about a field
of a variable of sort `d` still makes sense after the variable is replaced by one of sort `c`,
whatever the fields of `c` are called. -/
theorem StrSort.Le.proj {after : Option Char} {c d : StrSort} (h : c ≤ d) :
    ∀ {before : List Char} {d' : StrSort}, d.proj before after = some d' →
    ∃ c', c.proj before after = some c' ∧ c' ≤ d' := by
  induction h with
  | str | strPlus | lit | num => intro _ _ h; simp [StrSort.proj] at h
  | @field c d x y hle _ =>
    intro before d' h
    cases before with
    | cons _ _ => simp [StrSort.proj, StrSort.projRest] at h
    | nil =>
      simp only [StrSort.proj, StrSort.projRest] at h ⊢
      split at h
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨c, by simp [*], hle⟩
      · simp at h
  | @tuple c₀ d₀ y c₁ r y' d₁ r' x δ x' hle₀ _ _ ih =>
    have hδ : d₀.chars δ = false → c₀.chars δ = false := fun hd => by
      cases hc : c₀.chars δ
      · rfl
      · rw [StrSort.Le.chars hle₀ hc] at hd; cases hd
    intro before d' h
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
        exact ih (by simpa only [StrSort.proj] using h)
      · simp at h
  | @unionL alts d _ ih =>
    intro before d' h
    have : ∀ l : List StrSort, (∀ a ∈ l, a ∈ alts) →
        ∃ bs, StrSort.projAll before after l = some bs ∧ ∀ b ∈ bs, b ≤ d' := by
      intro l hl
      induction l with
      | nil => exact ⟨[], rfl, by simp⟩
      | cons a r ihr =>
        obtain ⟨b, hb, hle⟩ := ih a (hl a (List.mem_cons_self ..)) h
        obtain ⟨bs, hbs, hles⟩ := ihr fun a ha => hl a (List.mem_cons_of_mem _ ha)
        refine ⟨b :: bs, by simp [StrSort.projAll, hb, hbs], ?_⟩
        intro b' hb'
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact hle
        · exact hles _ hb'
    obtain ⟨bs, hbs, hles⟩ := this alts fun _ ha => ha
    exact ⟨.union bs, by simp [StrSort.proj, hbs], .unionL hles⟩
  | unionR ha _ ih =>
    intro before d' h
    simp only [StrSort.proj, Option.map_eq_some_iff] at h
    obtain ⟨bs, hbs, rfl⟩ := h
    obtain ⟨b, hb, hab⟩ := StrSort.projAll_mem hbs ha
    obtain ⟨c', hc', hle⟩ := ih hab
    exact ⟨c', hc', .unionR hb hle⟩
  | @withoutL _ _ cs _ ih =>
    intro before d' h
    obtain ⟨c', hc', hle⟩ := ih h
    exact ⟨.without c' cs, by simp [StrSort.proj, hc'], .withoutL hle⟩
  | withoutR _ hcs ih =>
    intro before d' h
    simp only [StrSort.proj, Option.map_eq_some_iff] at h
    obtain ⟨d'', hd'', rfl⟩ := h
    obtain ⟨c', hc', hle⟩ := ih hd''
    refine ⟨c', hc', .withoutR hle fun ch hch => ?_⟩
    cases hc : c'.chars ch
    · rfl
    · rw [← hcs ch hch, StrSort.proj_chars hc' hc]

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
  | str | strPlus | num | lit | tuple | unionR | withoutR => cases hD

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
  | str | strPlus | num | lit | field | unionR | withoutR => cases hD

private theorem StrSort.Le.trans_union {c e : StrSort} {alts : List StrSort}
    (h : c ≤ .union alts) (ih : ∀ a ∈ alts, ∀ {c : StrSort}, c ≤ a → c ≤ e) : c ≤ e := by
  generalize hD : StrSort.union alts = D at h
  induction h with
  | unionR ha h' => cases hD; exact ih _ ha h'
  | unionL _ ih' => exact .unionL fun a ha => ih' a ha hD
  | withoutL _ ih' => exact .withoutL (ih' hD)
  | str | strPlus | num | lit | field | tuple | withoutR => cases hD

private theorem StrSort.Le.trans_without {c d e : StrSort} {cs : List Char}
    (h : c ≤ .without d cs) (ih : ∀ {c : StrSort}, c ≤ d → c ≤ e) : c ≤ e := by
  generalize hD : StrSort.without d cs = D at h
  induction h with
  | withoutR h' => cases hD; exact ih h'
  | unionL _ ih' => exact .unionL fun a ha => ih' a ha hD
  | withoutL _ ih' => exact .withoutL (ih' hD)
  | str | strPlus | num | lit | field | tuple | unionR => cases hD

theorem StrSort.Le.trans {c₁ c₂ c₃ : StrSort} (h₁ : c₁ ≤ c₂) (h₂ : c₂ ≤ c₃) : c₁ ≤ c₃ := by
  induction h₂ generalizing c₁ with
  | str => exact .str
  | strPlus h => exact .strPlus (h₁.nonempty h)
  | num h => exact .num (h₁.numeric h)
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
