/-!
# Small utilities
-/

namespace SchemaTypes

/-- `Forall₂ R as bs` holds when `as` and `bs` have the same length and `R` relates their elements
pointwise. -/
inductive Forall₂ (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall₂ R [] []
  | cons : R a b → Forall₂ R as bs → Forall₂ R (a :: as) (b :: bs)

namespace Forall₂

theorem length_eq {R : α → β → Prop} : Forall₂ R as bs → as.length = bs.length
  | .nil => rfl
  | .cons _ h => by simp [h.length_eq]

end Forall₂

/-- Boolean version of `Forall₂`. -/
def all₂ (r : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => r a b && all₂ r as bs
  | _, _ => false

theorem all₂_iff {r : α → β → Bool} {R : α → β → Prop} (h : ∀ a b, r a b = true ↔ R a b) :
    ∀ {as bs}, all₂ r as bs = true ↔ Forall₂ R as bs
  | [], [] => by simp [all₂, Forall₂.nil]
  | [], _ :: _ => by simp [all₂]; nofun
  | _ :: _, [] => by simp [all₂]; nofun
  | a :: as, b :: bs => by
    simp only [all₂, Bool.and_eq_true, h, all₂_iff h]
    constructor
    · intro ⟨h₁, h₂⟩; exact .cons h₁ h₂
    · intro h; cases h; constructor <;> assumption

end SchemaTypes
