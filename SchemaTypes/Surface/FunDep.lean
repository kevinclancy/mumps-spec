import SchemaTypes.Surface.Syntax

/-!
# Functional dependencies

A predicate signature may declare functional dependencies among its formals (`FunDep`), written
`where x₁, …, xₘ -> y₁, …, yₖ`: any two tuples of the predicate that agree on the `xᵢ` agree on the
`yⱼ`. The notation follows Haskell's functional dependencies on multi-parameter type classes, and
the use follows the keys of relational and XML schemas: a dependency whose left-hand side includes
the keys of an enclosing dictionary is a key relative to that dictionary.

Rule `Q-Pred` lets a predicate be passed where a predicate with other dependencies is expected if
its own dependencies *derive* the expected ones. This file decides derivation with the textbook
algorithm, the *attribute closure*: the closure of the formals `A` under `fds` is the least set
that contains `A` and contains the right-hand side of each dependency whose left-hand side it
contains. `fd` is derived when the closure of `fd.lhs` contains `fd.rhs`.

The semantic soundness of derivation is `FunDep.derives_sound` (in
`SchemaTypes.Semantics.Types`). This file proves that the closure computed in a bounded number of
passes is the least closed set (`closure_closed`, `closure_least`), from which derivation is
reflexive and transitive (`derives_refl`, `derives_trans`), so `Q-Pred` is a preorder.
-/

namespace SchemaTypes.Surface

namespace FunDep

/-- The dependency `fd` applies to the formals `A`: its left-hand side is among them. -/
def applies (A : List Nat) (fd : FunDep) : Bool := fd.lhs.all A.contains

/-- One pass of the attribute closure: add the right-hand side of every dependency of `fds` that
applies to `A`. -/
def step (fds : List FunDep) (A : List Nat) : List Nat :=
  A ++ (fds.filter (applies A)).flatMap FunDep.rhs

/-- The *attribute closure* of the formals `A` under `fds`: the formals that `A` determines.
`fds.length + 1` passes reach the fixed point (`closure_closed`). -/
def closure (fds : List FunDep) (A : List Nat) : List Nat :=
  Nat.repeat (step fds) (fds.length + 1) A

/-- `fds` derives `fd` (by Armstrong's axioms): the closure of `fd.lhs` contains `fd.rhs`. -/
def derives (fds : List FunDep) (fd : FunDep) : Bool :=
  fd.rhs.all (closure fds fd.lhs).contains

/-- A functional dependency of a signature with `n` formals is well formed: both sides are nonempty
and mention only formals. -/
def wf (n : Nat) (fd : FunDep) : Bool :=
  !fd.lhs.isEmpty && !fd.rhs.isEmpty && (fd.lhs ++ fd.rhs).all (· < n)

/-! ## The closure -/

variable {fds : List FunDep} {A B C : List Nat} {fd : FunDep}

theorem applies_iff : applies A fd = true ↔ fd.lhs ⊆ A := by
  simp only [applies, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun h _ ha => h _ ha, fun h _ ha => h ha⟩

theorem mem_step {i : Nat} : i ∈ step fds A ↔ i ∈ A ∨ ∃ fd ∈ fds, fd.lhs ⊆ A ∧ i ∈ fd.rhs := by
  simp only [step, List.mem_append, List.mem_flatMap, List.mem_filter, applies_iff, and_assoc]

theorem subset_step : A ⊆ step fds A := fun _ h => mem_step.mpr (.inl h)

theorem rhs_subset_step (hfd : fd ∈ fds) (h : fd.lhs ⊆ A) : fd.rhs ⊆ step fds A :=
  fun _ hi => mem_step.mpr (.inr ⟨fd, hfd, h, hi⟩)

theorem step_mono (h : A ⊆ B) : step fds A ⊆ step fds B := by
  intro i hi
  rcases mem_step.mp hi with hi | ⟨fd, hfd, hl, hr⟩
  · exact subset_step (h hi)
  · exact rhs_subset_step hfd (List.Subset.trans hl h) hr

/-- `A` is *closed* under `fds` when a pass adds nothing to it. -/
abbrev Closed (fds : List FunDep) (C : List Nat) : Prop := step fds C ⊆ C

theorem Closed.rhs (hC : Closed fds C) (hfd : fd ∈ fds) (h : fd.lhs ⊆ C) : fd.rhs ⊆ C :=
  List.Subset.trans (rhs_subset_step hfd h) hC

theorem iter_mono (fds : List FunDep) (A : List Nat) :
    ∀ {m n : Nat}, m ≤ n → Nat.repeat (step fds) m A ⊆ Nat.repeat (step fds) n A
  | m, 0, h => by rw [Nat.le_zero.mp h]; exact List.Subset.refl _
  | m, n + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact List.Subset.trans (iter_mono fds A (Nat.le_of_lt_succ h)) subset_step
    · exact List.Subset.refl _

theorem iter_least (hA : A ⊆ C) (hC : Closed fds C) :
    ∀ n, Nat.repeat (step fds) n A ⊆ C
  | 0 => hA
  | n + 1 => List.Subset.trans (step_mono (iter_least hA hC n)) hC

theorem subset_closure : A ⊆ closure fds A := iter_mono fds A (Nat.zero_le _)

/-- **The closure is the least closed set containing `A`.** -/
theorem closure_least (hA : A ⊆ C) (hC : Closed fds C) : closure fds A ⊆ C :=
  iter_least hA hC _

/-! ### The closure is closed

The number of dependencies that apply grows with every pass that adds a formal, and it is at most
`fds.length`. When a pass does not change it, the pass after it adds nothing. -/

/-- The number of dependencies of `fds` that apply to `A`. -/
def count (fds : List FunDep) (A : List Nat) : Nat := (fds.filter (applies A)).length

theorem length_filter_le {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    have ih := length_filter_le l fun y hy => h y (.tail _ hy)
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp only [Bool.false_eq_true, ↓reduceIte,
      List.length_cons]
    · exact ih
    · exact Nat.le_succ_of_le ih
    · exact absurd (h x (.head _) hp) (by simp [hq])
    · exact Nat.succ_le_succ ih

/-- If `p` implies `q` on `l` and they select equally many elements, they agree on `l`. -/
theorem of_length_filter_eq {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) →
      (l.filter p).length = (l.filter q).length → ∀ x ∈ l, q x = true → p x = true
  | [], _, _, _, hx, _ => nomatch hx
  | x :: l, h, he, y, hy, hqy => by
    have hle := length_filter_le l fun z hz => h z (.tail _ hz)
    have ih := of_length_filter_eq l (fun z hz => h z (.tail _ hz))
    simp only [List.filter_cons] at he
    cases hp : p x <;> cases hq : q x <;>
      simp only [hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons] at he
    · cases hy with
      | head => simp [hq] at hqy
      | tail _ hy => exact ih he y hy hqy
    · omega
    · exact absurd (h x (.head _) hp) (by simp [hq])
    · cases hy with
      | head => exact hp
      | tail _ hy => exact ih (Nat.succ.inj he) y hy hqy

theorem count_le : count fds A ≤ fds.length := List.length_filter_le _ _

theorem applies_mono (h : A ⊆ B) : applies A fd = true → applies B fd = true := by
  simp only [applies_iff]; exact fun hl => List.Subset.trans hl h

theorem count_mono (h : A ⊆ B) : count fds A ≤ count fds B :=
  length_filter_le fds fun _ _ => applies_mono h

/-- A pass that does not change the number of dependencies that apply is followed by a pass that
adds nothing. -/
theorem closed_of_count_eq (h : count fds A = count fds (step fds A)) : Closed fds (step fds A) := by
  intro i hi
  rcases mem_step.mp hi with hi | ⟨fd, hfd, hl, hr⟩
  · exact hi
  · have happ := of_length_filter_eq fds (fun _ _ => applies_mono subset_step) h fd hfd
      (applies_iff.mpr hl)
    exact rhs_subset_step hfd (applies_iff.mp happ) hr

/-- If the count grows in each of the first `n` passes, it is at least `n` after them. -/
theorem le_count_iter (fds : List FunDep) (A : List Nat) : ∀ n,
    (∀ k < n, count fds (Nat.repeat (step fds) k A) < count fds (Nat.repeat (step fds) (k + 1) A)) →
      n ≤ count fds (Nat.repeat (step fds) n A)
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    have := le_count_iter fds A n fun k hk => h k (Nat.lt_succ_of_lt hk)
    have := h n (Nat.lt_succ_self n)
    omega

/-- After a pass that leaves the count unchanged, the passes add nothing. -/
theorem iter_stable {k : Nat} (hc : Closed fds (Nat.repeat (step fds) k A)) :
    ∀ j, Nat.repeat (step fds) (k + j) A ⊆ Nat.repeat (step fds) k A
  | 0 => List.Subset.refl _
  | j + 1 => List.Subset.trans (step_mono (iter_stable hc j)) hc

/-- **The closure is closed.** -/
theorem closure_closed : Closed fds (closure fds A) := by
  -- some pass among the first `fds.length + 1` leaves the count unchanged
  obtain ⟨k, hk, heq⟩ : ∃ k < fds.length + 1, count fds (Nat.repeat (step fds) k A) =
      count fds (Nat.repeat (step fds) (k + 1) A) := by
    apply Classical.byContradiction
    intro hne
    have hlt : ∀ k < fds.length + 1, count fds (Nat.repeat (step fds) k A) <
        count fds (Nat.repeat (step fds) (k + 1) A) := fun k hk =>
      Nat.lt_of_le_of_ne (count_mono subset_step) fun he => hne ⟨k, hk, he⟩
    have h₁ := le_count_iter fds A (fds.length + 1) hlt
    have h₂ := @count_le fds (Nat.repeat (step fds) (fds.length + 1) A)
    omega
  -- from then on, nothing is added
  have hc : Closed fds (Nat.repeat (step fds) (k + 1) A) := closed_of_count_eq heq
  have hN := iter_stable hc (fds.length + 1 - k)
  rw [show k + 1 + (fds.length + 1 - k) = fds.length + 1 + 1 by omega] at hN
  exact List.Subset.trans hN (iter_mono fds A (by omega))

/-! ## Derivation is a preorder -/

theorem derives_iff : derives fds fd = true ↔ fd.rhs ⊆ closure fds fd.lhs := by
  simp only [derives, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun h _ ha => h _ ha, fun h _ ha => h ha⟩

/-- Every dependency of `fds` is derived from `fds`. -/
theorem derives_of_mem (hfd : fd ∈ fds) : derives fds fd = true :=
  derives_iff.mpr (closure_closed.rhs hfd subset_closure)

/-- A set closed under `fds₁` is closed under every dependency that `fds₁` derives. -/
theorem Closed.of_derives {fds₁ : List FunDep} (hC : Closed fds₁ C) (hd : derives fds₁ fd = true)
    (hl : fd.lhs ⊆ C) : fd.rhs ⊆ C :=
  List.Subset.trans (derives_iff.mp hd) (closure_least hl hC)

/-- **Transitivity.** If `fds₁` derives each of `fds₂`, it derives whatever `fds₂` derives. -/
theorem derives_trans {fds₁ fds₂ : List FunDep} (h₁ : ∀ g ∈ fds₂, derives fds₁ g = true)
    (h₂ : derives fds₂ fd = true) : derives fds₁ fd = true := by
  have hC : Closed fds₁ (closure fds₁ fd.lhs) := closure_closed
  have hC₂ : Closed fds₂ (closure fds₁ fd.lhs) := by
    intro i hi
    rcases mem_step.mp hi with hi | ⟨g, hg, hl, hr⟩
    · exact hi
    · exact hC.of_derives (h₁ g hg) hl hr
  exact derives_iff.mpr <|
    List.Subset.trans (derives_iff.mp h₂) (closure_least subset_closure hC₂)

end FunDep

end SchemaTypes.Surface
