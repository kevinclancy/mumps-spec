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

theorem StrSort.Le.refl : ∀ (c : StrSort), c ≤ c
  | .str => .str
  | .strPlus => .strPlus
  | .lit _ => .lit

theorem StrSort.Le.trans {c₁ c₂ c₃ : StrSort} (h₁ : c₁ ≤ c₂) (h₂ : c₂ ≤ c₃) : c₁ ≤ c₃ := by
  cases h₂ with
  | str => exact .str
  | lit => exact h₁
  | strPlus => exact h₁
  | litPlus h => cases h₁; exact .litPlus h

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
