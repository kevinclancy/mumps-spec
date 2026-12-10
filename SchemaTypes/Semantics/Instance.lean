/-!
# Database instances

A database instance maps each *path*, a list of strings, to the value stored there, if any. The
whole database is one instance. The first string of a path is the name of a global and the rest
are its subscripts, so the MUMPS node `^customers(c,"card",k)` is the path
`["customers", c, "card", k]`.

In MUMPS a node exists exactly when it or a node below it has a value. An instance records only
the values, so a node with no value below it is not represented at all, and two instances are
equal exactly when they store the same values at the same paths (`Instance.ext`). An absent key
and a key whose sub-instance is empty are the same thing.

Instances need not be finite. `Instance.Finite` states finiteness separately: the semantics of
schemas does not need it, and `SET` and `KILL` preserve it.
-/

namespace SchemaTypes

/-- A database instance: the value stored at each path, if any. -/
abbrev Instance := List String → Option String

namespace Instance

theorem ext {I J : Instance} (h : ∀ l, I l = J l) : I = J := funext h

/-- The empty instance. -/
def empty : Instance := fun _ => none

/-- `I / t`: the sub-instance below the key `t`. -/
def sub (I : Instance) (t : String) : Instance := fun l => I (t :: l)

/-- The sub-instance below the path `p`. -/
def subPath (I : Instance) (p : List String) : Instance := fun l => I (p ++ l)

/-- `I` stores at least one value. -/
def Nonempty (I : Instance) : Prop := ∃ l v, I l = some v

/-- `I` is *active* at `p` when a value is stored at `p` or below it. This is when MUMPS's
`$DATA` is nonzero. The *keys* of `I` are the strings `t` such that `I` is active at `[t]`. -/
def Active (I : Instance) (p : List String) : Prop := (I.subPath p).Nonempty

/-- `SET ^p = v`. -/
def set (I : Instance) (p : List String) (v : String) : Instance :=
  fun l => if l = p then some v else I l

/-- `KILL ^p`: remove the value at `p` and every value below it. -/
def kill (I : Instance) (p : List String) : Instance :=
  fun l => if p <+: l then none else I l

/-- The instance that stores `s` at the root and nothing else. -/
def leaf (s : String) : Instance := empty.set [] s

/-- `I` stores finitely many values. -/
def Finite (I : Instance) : Prop := ∃ ps : List (List String), ∀ l v, I l = some v → l ∈ ps

/-! ## Basic equations -/

@[simp] theorem empty_apply (l : List String) : empty l = none := rfl
@[simp] theorem sub_apply (I : Instance) (t : String) (l : List String) :
    I.sub t l = I (t :: l) := rfl
@[simp] theorem subPath_apply (I : Instance) (p l : List String) :
    I.subPath p l = I (p ++ l) := rfl

@[simp] theorem empty_sub (t : String) : empty.sub t = empty := rfl

@[simp] theorem subPath_nil (I : Instance) : I.subPath [] = I := rfl
theorem subPath_cons (I : Instance) (t : String) (p : List String) :
    I.subPath (t :: p) = (I.sub t).subPath p := rfl

/-! ## `set` -/

/-- Reading a path of a `set` instance. -/
@[simp] theorem set_apply (I : Instance) (p : List String) (v : String) (l : List String) :
    I.set p v l = if l = p then some v else I l := rfl

theorem set_apply_self (I : Instance) (p : List String) (v : String) :
    I.set p v p = some v := by simp [set]

@[simp] theorem set_cons_apply_nil (I : Instance) (t : String) (p : List String) (v : String) :
    I.set (t :: p) v [] = I [] := by simp [set]

/-- Setting below the key `t` changes only the sub-instance at `t`. The `simp` lemmas are the two
cases, `sub_set_cons_self` and `sub_set_cons_of_ne`. -/
theorem sub_set_cons (I : Instance) (t u : String) (p : List String) (v : String) :
    (I.set (t :: p) v).sub u = if u = t then (I.sub u).set p v else I.sub u := by
  apply ext; intro l
  by_cases h : u = t <;> simp [set, sub, h]

@[simp] theorem sub_set_cons_self (I : Instance) (t : String) (p : List String) (v : String) :
    (I.set (t :: p) v).sub t = (I.sub t).set p v := by simp [sub_set_cons]

@[simp] theorem sub_set_cons_of_ne (I : Instance) {t u : String} (p : List String) (v : String)
    (h : u ≠ t) : (I.set (t :: p) v).sub u = I.sub u := by simp [sub_set_cons, h]

@[simp] theorem set_nil_sub (I : Instance) (t : String) (v : String) :
    (I.set [] v).sub t = I.sub t := by
  apply ext; intro l; simp [set, sub]

/-! ## `kill` -/

@[simp] theorem kill_nil (I : Instance) : I.kill [] = empty := by
  apply ext; intro l; simp [kill]

@[simp] theorem kill_cons_apply_nil (I : Instance) (t : String) (p : List String) :
    I.kill (t :: p) [] = I [] := by simp [kill]

/-- Killing below the key `t` changes only the sub-instance at `t`. -/
theorem sub_kill_cons (I : Instance) (t u : String) (p : List String) :
    (I.kill (t :: p)).sub u = if u = t then (I.sub u).kill p else I.sub u := by
  apply ext; intro l
  by_cases h : u = t
  · simp [kill, sub, h, List.cons_prefix_cons]
  · have : ¬ t = u := fun h' => h h'.symm
    simp [kill, sub, h, this, List.cons_prefix_cons]

@[simp] theorem sub_kill_cons_self (I : Instance) (t : String) (p : List String) :
    (I.kill (t :: p)).sub t = (I.sub t).kill p := by simp [sub_kill_cons]

@[simp] theorem sub_kill_cons_of_ne (I : Instance) {t u : String} (p : List String) (h : u ≠ t) :
    (I.kill (t :: p)).sub u = I.sub u := by simp [sub_kill_cons, h]

/-- `KILL` only removes values. -/
theorem apply_of_kill_apply {I : Instance} {p l : List String} {v : String}
    (h : I.kill p l = some v) : I l = some v := by
  simp only [kill] at h
  split at h
  · cases h
  · exact h

/-- A node with no value has none after a `KILL`. -/
theorem kill_apply_of_none {I : Instance} {p l : List String} (h : I l = none) :
    I.kill p l = none := by
  cases hk : I.kill p l with
  | none => rfl
  | some v => rw [apply_of_kill_apply hk] at h; cases h

/-! ## `leaf` -/

@[simp] theorem leaf_apply_nil (s : String) : leaf s [] = some s := rfl
@[simp] theorem leaf_sub (s : String) (t : String) : (leaf s).sub t = empty := by
  simp [leaf]

@[simp] theorem empty_set_nil (s : String) : empty.set [] s = leaf s := rfl

@[simp] theorem leaf_set_nil (s v : String) : (leaf s).set [] v = leaf v := by
  apply ext; intro l; cases l <;> simp [leaf, set]

/-! ## `Nonempty` and `Active` -/

@[simp] theorem not_nonempty_empty : ¬ empty.Nonempty := by simp [Nonempty]

theorem eq_empty_of_not_nonempty {I : Instance} (h : ¬ I.Nonempty) : I = empty := by
  apply ext; intro l
  cases hl : I l with
  | none => rfl
  | some v => exact absurd ⟨l, v, hl⟩ h

theorem not_nonempty_iff {I : Instance} : ¬ I.Nonempty ↔ I = empty :=
  ⟨eq_empty_of_not_nonempty, fun h => h ▸ not_nonempty_empty⟩

@[simp] theorem set_nonempty (I : Instance) (p : List String) (v : String) :
    (I.set p v).Nonempty := ⟨p, v, by simp⟩

@[simp] theorem leaf_nonempty (s : String) : (leaf s).Nonempty := set_nonempty _ _ _

/-- An instance is nonempty if one of its sub-instances is. -/
theorem Nonempty.of_sub {I : Instance} {t : String} (h : (I.sub t).Nonempty) : I.Nonempty := by
  obtain ⟨l, v, hv⟩ := h
  exact ⟨t :: l, v, hv⟩

/-- `KILL` does not make an empty instance nonempty. -/
theorem Nonempty.of_kill {I : Instance} {p : List String} (h : (I.kill p).Nonempty) :
    I.Nonempty := by
  obtain ⟨l, v, hv⟩ := h
  exact ⟨l, v, apply_of_kill_apply hv⟩

@[simp] theorem active_nil (I : Instance) : I.Active [] ↔ I.Nonempty := Iff.rfl

@[simp] theorem active_cons (I : Instance) (t : String) (p : List String) :
    I.Active (t :: p) ↔ (I.sub t).Active p := Iff.rfl

/-! ## Finiteness -/

theorem Finite.empty : empty.Finite := ⟨[], by simp⟩

theorem Finite.set {I : Instance} (h : I.Finite) (p : List String) (v : String) :
    (I.set p v).Finite := by
  obtain ⟨ps, hps⟩ := h
  refine ⟨p :: ps, fun l w hl => ?_⟩
  by_cases hp : l = p
  · simp [hp]
  · simp only [Instance.set, hp, ite_false] at hl
    exact List.mem_cons_of_mem _ (hps l w hl)

theorem Finite.kill {I : Instance} (h : I.Finite) (p : List String) : (I.kill p).Finite := by
  obtain ⟨ps, hps⟩ := h
  refine ⟨ps, fun l w hl => ?_⟩
  by_cases hp : p <+: l
  · simp [Instance.kill, hp] at hl
  · simp only [Instance.kill, hp, ite_false] at hl
    exact hps l w hl

end Instance

end SchemaTypes
