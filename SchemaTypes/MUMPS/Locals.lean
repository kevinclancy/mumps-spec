import SchemaTypes.MUMPS.Spec

/-!
# The local variables of the caller

A function shares the local variables of its caller, so a `SET x=e` without an earlier `NEW x` changes
the caller's `x`, unless `x` is a parameter. `Func.leaks` lists the variables that a function may change
in this way, and `Func.call_loc` proves that a function for which the list is empty leaves all variables
of its caller as they were:
```
example : book.leaks = [] := by decide
```
The check does not run the function. A `NEW` in the body of an `IF` counts only in that body, because the
body may not have run. So the list may contain a variable that no run changes, but never misses one.
-/

namespace SchemaTypes.MUMPS

/-- The variables that a command has saved with `NEW` whenever it completes. -/
def Cmd.news : Cmd → List String
  | .newLocal x => [x]
  | .seq c₁ c₂ => c₂.news ++ c₁.news
  | .set .. | .kill _ | .setLocal .. | .ifThen .. => []

/-- The variables that a command may set although they are not in `N`, the variables saved before it, and
it has not saved them itself. -/
def Cmd.leaks (N : List String) : Cmd → List String
  | .setLocal x _ => if x ∈ N then [] else [x]
  | .seq c₁ c₂ => c₁.leaks N ++ c₂.leaks (c₁.news ++ N)
  | .ifThen _ body => body.leaks N
  | .set .. | .kill _ | .newLocal _ => []

/-- The variables of its caller that a function may change: those that it sets, although they are not
parameters, without a `NEW` before. -/
def Func.leaks (f : Func) : List String := f.body.leaks f.params

/-- What `restore` gives a variable depends on the variable's current value only if it was not saved. -/
theorem restore_congr {y : String} : ∀ {r : List (String × Option String)} {L L' : Locals},
    (y ∉ r.map Prod.fst → L y = L' y) → restore r L y = restore r L' y
  | [], _, _, h => h (by simp)
  | (x, v) :: r, _, _, h => restore_congr (r := r) fun hy => by
      by_cases hx : y = x
      · simp [hx]
      · simpa [hx] using h (by simp [hx, hy])

/-- A command without leaks does not change the values that the end of the function gives back, except
those of the variables `P`, which stand for the parameters. -/
theorem exec_restore {P : List String} : ∀ {c : Cmd} {N : List String} {s s' : State},
    exec c s = .ok s' → c.leaks N = [] → (∀ x ∈ N, x ∈ P ∨ x ∈ s.saved.map Prod.fst) →
    (∀ y, y ∉ P → restore s'.saved s'.loc y = restore s.saved s.loc y) ∧
      ∀ x ∈ c.news ++ N, x ∈ P ∨ x ∈ s'.saved.map Prod.fst
  | .set g e, N, s, s', h, _, hN => by
    simp only [exec] at h
    split at h <;> cases h
    exact ⟨fun _ _ => rfl, by simpa [Cmd.news] using hN⟩
  | .kill g, N, s, s', h, _, hN => by
    simp only [exec] at h
    split at h <;> cases h
    exact ⟨fun _ _ => rfl, by simpa [Cmd.news] using hN⟩
  | .setLocal x e, N, s, s', h, hl, hN => by
    simp only [exec] at h
    split at h <;> cases h
    have hx : x ∈ N := by
      by_cases hx : x ∈ N
      · exact hx
      · simp [Cmd.leaks, hx] at hl
    refine ⟨fun y hy => restore_congr fun hs => ?_, by simpa [Cmd.news] using hN⟩
    have : y ≠ x := by
      rintro rfl
      exact (hN _ hx).elim hy hs
    simp [this]
  | .newLocal x, N, s, s', h, _, hN => by
    simp only [exec] at h
    cases h
    refine ⟨fun y _ => ?_, ?_⟩
    · simp only [restore]
      refine restore_congr fun _ => ?_
      by_cases hx : y = x <;> simp [hx]
    · intro y hy
      simp only [Cmd.news, List.cons_append, List.nil_append, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact .inr (by simp)
      · exact (hN y hy).imp_right fun h => by simp only [List.map_cons, List.mem_cons]; exact .inr h
  | .seq c₁ c₂, N, s, s', h, hl, hN => by
    simp only [exec] at h
    split at h
    · next s₁ h₁ =>
      simp only [Cmd.leaks, List.append_eq_nil_iff] at hl
      obtain ⟨hr₁, hn₁⟩ := exec_restore h₁ hl.1 hN
      obtain ⟨hr₂, hn₂⟩ := exec_restore h hl.2 hn₁
      exact ⟨fun y hy => (hr₂ y hy).trans (hr₁ y hy), by simpa [Cmd.news] using hn₂⟩
    · cases h
  | .ifThen cs body, N, s, s', h, hl, hN => by
    simp only [exec] at h
    split at h
    · obtain ⟨hr, hn⟩ := exec_restore h (by simpa [Cmd.leaks] using hl) hN
      exact ⟨hr, fun x hx => hn x (by simp only [Cmd.news, List.nil_append] at hx; simp [hx])⟩
    · cases h; exact ⟨fun _ _ => rfl, by simpa [Cmd.news] using hN⟩
    · cases h

theorem bindArgs_of_not_mem {y : String} : ∀ {ps vs : List String} {L : Locals},
    y ∉ ps → bindArgs ps vs L y = L y
  | [], _, _, _ => by simp [bindArgs]
  | _ :: _, [], _, _ => by simp [bindArgs]
  | x :: ps, v :: vs, L, h => by
    simp only [List.mem_cons, not_or] at h
    simp [bindArgs, bindArgs_of_not_mem h.2, h.1]

/-- A function without leaks leaves the local variables of its caller as they were. -/
theorem Func.call_loc {f : Func} (hf : f.leaks = []) {args : List String} {glo : Instance}
    {L : Locals} {s : State} (h : f.call args glo L = .ok s) : s.loc = L := by
  simp only [Func.call] at h
  split at h
  · next s₁ h₁ =>
    cases h
    funext y
    by_cases hy : y ∈ f.params
    · simp [State.leave, hy]
    · have := (exec_restore (P := f.params) h₁ hf fun x hx => .inl hx).1 y hy
      simpa [State.leave, hy, restore, bindArgs_of_not_mem hy] using this
  · cases h

end SchemaTypes.MUMPS
