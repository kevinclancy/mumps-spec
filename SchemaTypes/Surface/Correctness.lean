import SchemaTypes.Surface.Check

/-!
# Correctness of the kind checker

We prove that each function of `SchemaTypes.Surface.Check` decides the corresponding judgment of
`SchemaTypes.Surface.Judgments`. The main result is

```
theorem kindOf_ok_iff : kindOf Δ Ω Γ τ = .ok κ ↔ HasKind Δ Ω Γ τ κ
```

which says that the checker is sound (every kind it returns is derivable) and complete (it
returns every derivable kind). Consequences:

* kinds are unique (`HasKind.unique`);
* every judgment is decidable, so `decide` proves that a particular type is a schema;
* `isSchema_iff` connects the Boolean `isSchema` to the proposition `IsSchema`.
-/

namespace SchemaTypes.Surface

/-! ## Lemmas about `Except` -/

section ExceptLemmas
variable {ε α β : Type} {x : Except ε α} {f : α → Except ε β}

@[simp] theorem Except.bind_eq_ok {b : β} : (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

@[simp] theorem Except.pure_eq_ok {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

@[simp] theorem Except.throw_ne_ok {e : ε} {b : α} : (throw e : Except ε α) ≠ .ok b := by
  simp [throw, throwThe, MonadExceptOf.throw]

@[simp] theorem Except.error_ne_ok {e : ε} {b : α} : (Except.error e : Except ε α) ≠ .ok b := by
  simp

@[simp] theorem exists_unit {P : Unit → Prop} : (∃ u, P u) ↔ P () :=
  ⟨fun ⟨(), h⟩ => h, fun h => ⟨(), h⟩⟩

@[simp] theorem ensure_eq_ok {b : Bool} {msg : String} {u : Unit} :
    ensure b msg = .ok u ↔ b = true := by
  cases b <;> simp [ensure]

@[simp] theorem ensure_true {msg : String} : ensure true msg = pure () := rfl

@[simp] theorem within_eq_ok {loc : String} {x : Except String α} {a : α} :
    within loc x = .ok a ↔ x = .ok a := by
  cases x <;> simp [within, Except.mapError]

end ExceptLemmas

/-! ## Index level -/

/-! ### String subsorting

`StrSort.leN n` tries every rule, so it is sound for every bound `n`; it is complete once `n`
bounds the combined size of the two sorts, because every premise of a rule is about smaller sorts.
-/

theorem StrSort.leN_sound : ∀ (n : Nat) (c d : StrSort), StrSort.leN n c d = true → c ≤ d
  | 0, _, _, h => by simp [StrSort.leN] at h
  | n + 1, c, d, h => by
    simp only [StrSort.leN, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · split at h
      · exact .str
      · exact .strPlus h
      · exact .num h
      · obtain ⟨a, ha, h⟩ := List.any_eq_true.mp h
        exact .unionR ha (leN_sound n c a h)
      · simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
        exact .withoutR (leN_sound n c _ h.1) h.2
      · simp only [Bool.and_eq_true] at h
        exact .onlyR (leN_sound n c _ h.1) h.2
      · simp at h
    · split at h
      · exact .unionL fun a ha => leN_sound n a d (List.all_eq_true.mp h a ha)
      · exact .withoutL (leN_sound n _ d h)
      · exact .onlyL (leN_sound n _ d h)
      · simp at h
    · split at h
      · simp only [decide_eq_true_eq] at h; subst h; exact .lit
      · exact .field (leN_sound n _ _ h)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, ho⟩, h₀⟩, h₁⟩ := h
        exact .tuple (fun h => by simpa [h] using ho) (leN_sound n _ _ h₀) (leN_sound n _ _ h₁)
      · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
        exact .numTuple (fun hq => h.1.resolve_left (by simp [hq])) (leN_sound n _ _ h.2)
      · simp at h

theorem StrSort.leN_complete {c d : StrSort} (h : c ≤ d) :
    ∀ n, c.size + d.size ≤ n → StrSort.leN n c d = true := by
  induction h with
  | str =>
    intro n hn; cases n with
    | zero => have := StrSort.size_pos .str; omega
    | succ n => simp [StrSort.leN]
  | strPlus h =>
    intro n hn; cases n with
    | zero => have := StrSort.size_pos .strPlus; omega
    | succ n => simp [StrSort.leN, h]
  | @num _ pos h =>
    intro n hn; cases n with
    | zero => have := StrSort.size_pos (.num pos); omega
    | succ n => simp [StrSort.leN, h]
  | @lit s =>
    intro n hn; cases n with
    | zero => have := StrSort.size_pos (.lit s); omega
    | succ n => simp [StrSort.leN]
  | field _ ih =>
    intro n hn; cases n with
    | zero => simp [StrSort.size] at hn
    | succ n =>
      simp only [StrSort.size, StrSort.sizeRest] at hn
      simp only [StrSort.leN, Bool.or_eq_true, Bool.false_eq_true, false_or]
      exact ih n (by omega)
  | @tuple o _ _ _ _ _ _ _ _ _ _ _ _ ho _ _ ih₀ ih₁ =>
    intro n hn; cases n with
    | zero => simp [StrSort.size] at hn
    | succ n =>
      simp only [StrSort.size_tuple_cons] at hn
      simp only [StrSort.leN, Bool.or_eq_true, Bool.false_eq_true, false_or, Bool.and_eq_true,
        decide_true, true_and]
      refine ⟨⟨?_, ih₀ n (by omega)⟩, ih₁ n (by omega)⟩
      cases h : o
      · exact .inl rfl
      · exact .inr (ho h)
  | @unionL alts d _ ih =>
    intro n hn; cases n with
    | zero => simp [StrSort.size] at hn
    | succ n =>
      simp only [StrSort.size] at hn
      simp only [StrSort.leN, Bool.or_eq_true]
      refine Or.inl (Or.inr (List.all_eq_true.mpr fun a ha => ih a ha n ?_))
      have := StrSort.size_le_sizeAll ha; omega
  | unionR ha _ ih =>
    intro n hn; cases n with
    | zero => simp [StrSort.size] at hn
    | succ n =>
      simp only [StrSort.size] at hn
      simp only [StrSort.leN, Bool.or_eq_true]
      refine Or.inl (Or.inl (List.any_eq_true.mpr ⟨_, ha, ih n ?_⟩))
      have := StrSort.size_le_sizeAll ha; omega
  | numTuple hpos _ ih =>
    intro n hn; cases n with
    | zero => simp [StrSort.size] at hn
    | succ n =>
      simp only [StrSort.size] at hn
      simp only [StrSort.leN, Bool.or_eq_true, Bool.false_eq_true, false_or, Bool.and_eq_true,
        Bool.not_eq_true']
      refine ⟨?_, ih n (by omega)⟩
      rename_i pos' pos _ _ _ _ _ _ _
      cases hp : pos'
      · exact .inl rfl
      · exact .inr (hpos hp)
  | onlyR _ hw ih =>
    intro n hn; cases n with
    | zero => simp [StrSort.size] at hn
    | succ n =>
      simp only [StrSort.size] at hn
      simp only [StrSort.leN, Bool.or_eq_true, Bool.and_eq_true]
      exact Or.inl (Or.inl ⟨ih n (by omega), hw⟩)
  | withoutL _ ih | onlyL _ ih =>
    intro n hn; cases n with
    | zero => simp [StrSort.size] at hn
    | succ n =>
      simp only [StrSort.size] at hn
      simp only [StrSort.leN, Bool.or_eq_true]
      exact Or.inl (Or.inr (ih n (by omega)))
  | withoutR _ hcs ih =>
    intro n hn; cases n with
    | zero => simp [StrSort.size] at hn
    | succ n =>
      simp only [StrSort.size] at hn
      simp only [StrSort.leN, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
        Bool.not_eq_true']
      exact Or.inl (Or.inl ⟨ih n (by omega), hcs⟩)

theorem StrSort.le_iff {c d : StrSort} : c.le d = true ↔ c ≤ d :=
  ⟨StrSort.leN_sound _ c d, fun h => StrSort.leN_complete h _ (Nat.le_refl _)⟩

/-! ### String sort formation -/

@[simp] theorem StrSort.wfAll_eq (alts : List StrSort) :
    StrSort.wfAll alts = alts.all StrSort.wf := by
  induction alts with
  | nil => rfl
  | cons a r ih => simp [StrSort.wfAll, ih]

mutual
theorem StrSort.wf_sound : ∀ c : StrSort, c.wf = true → c.Wf
  | .str, _ => .str
  | .strPlus, _ => .strPlus
  | .lit _, _ => .lit
  | .num _, _ => .num
  | .tuple _ c rest, h => by
    simp only [StrSort.wf, Bool.and_eq_true] at h
    exact StrSort.wfRest_sound c rest (StrSort.wf_sound c h.1) h.2
  | .union alts, h => by
    simp only [StrSort.wf, Bool.and_eq_true] at h
    exact .union (StrSort.wfAll_sound alts h.1) (StrSort.allApart_iff.mp h.2)
  | .numTuple _ _ _ c, h => by
    simp only [StrSort.wf, Bool.and_eq_true] at h
    exact .numTuple (StrSort.wf_sound c h.1) h.2
  | .only c _, h => .only (StrSort.wf_sound c (by simpa only [StrSort.wf] using h))
  | .without c _, h => .without (StrSort.wf_sound c (by simpa only [StrSort.wf] using h))
theorem StrSort.wfRest_sound : ∀ (c : StrSort) (rest : List (Char × Bool × String × StrSort)) {x : String},
    c.Wf → StrSort.wfRest c rest = true → (StrSort.tuple x c rest).Wf
  | _, [], _, hc, _ => .field hc
  | _, (_, _, _, e) :: r, _, hc, h => by
    simp only [StrSort.wfRest, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact .tuple hc h.1.1.1 h.1.1.2 (StrSort.wfRest_sound e r (StrSort.wf_sound e h.1.2) h.2)
theorem StrSort.wfAll_sound : ∀ alts : List StrSort, StrSort.wfAll alts = true → ∀ a ∈ alts, a.Wf
  | [], _ => nofun
  | b :: r, h => by
    simp only [StrSort.wfAll, Bool.and_eq_true] at h
    intro a ha
    cases ha with
    | head => exact StrSort.wf_sound b h.1
    | tail _ ha => exact StrSort.wfAll_sound r h.2 a ha
end

theorem StrSort.wf_complete {c : StrSort} (h : c.Wf) : c.wf = true := by
  induction h with
  | str | strPlus | lit | num => rfl
  | field _ ih => simp [StrSort.wf, StrSort.wfRest, ih]
  | tuple _ hδ hs _ ih₁ ih₂ =>
    simp only [StrSort.wf, Bool.and_eq_true] at ih₂
    simp [StrSort.wf, StrSort.wfRest, ih₁, hδ, hs, ih₂.1, ih₂.2]
  | union _ hd ih =>
    simp only [StrSort.wf, StrSort.wfAll_eq, Bool.and_eq_true, List.all_eq_true]
    exact ⟨ih, StrSort.allApart_iff.mpr hd⟩
  | numTuple _ he ih => simp [StrSort.wf, ih, he]
  | without _ ih | only _ ih => simpa [StrSort.wf] using ih

theorem StrSort.wf_iff {c : StrSort} : c.wf = true ↔ c.Wf :=
  ⟨StrSort.wf_sound c, StrSort.wf_complete⟩

instance : DecidablePred StrSort.Wf := fun _ => decidable_of_iff _ StrSort.wf_iff

theorem checkStrSort_ok_iff {c : StrSort} : checkStrSort c = .ok () ↔ c.Wf := by
  simp [checkStrSort, StrSort.wf_iff]

theorem checkStrSorts_ok_iff : ∀ {cs : List StrSort}, checkStrSorts cs = .ok () ↔ ∀ c ∈ cs, c.Wf
  | [] => by simp [checkStrSorts]
  | c :: cs => by
    simp [checkStrSorts, checkStrSort_ok_iff, checkStrSorts_ok_iff (cs := cs)]

instance : DecidableRel (α := StrSort) (· ≤ ·) := fun _ _ => decidable_of_iff _ StrSort.le_iff

theorem IdxSort.le_iff : ∀ {q₁ q₂ : IdxSort}, q₁.le q₂ = true ↔ q₁ ≤ q₂
  | .str c, .str d => by
    simp only [IdxSort.le, StrSort.le_iff]
    constructor
    · exact .str
    · intro h; cases h; assumption
  | .pred S₁, .pred S₂ => by
    simp only [IdxSort.le, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      all₂_iff (fun _ _ => StrSort.le_iff)]
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
      exact .pred h₁ (fun α => ⟨h₂ α, h₃ α⟩) h₄
    · intro h
      cases h with
      | pred h₁ h₂ h₄ => exact ⟨⟨⟨h₁, fun α hα => (h₂ α).1 hα⟩, fun α hα => (h₂ α).2 hα⟩, h₄⟩
  | .str _, .pred _ => by simp only [IdxSort.le, Bool.false_eq_true, false_iff]; nofun
  | .pred _, .str _ => by simp only [IdxSort.le, Bool.false_eq_true, false_iff]; nofun

instance : DecidableRel (α := IdxSort) (· ≤ ·) := fun _ _ => decidable_of_iff _ IdxSort.le_iff

/-- Solves the goals `(b₁ = true ↔ P) ∧ (b₂ = true ↔ Q)` where `b₁` and `b₂` are Boolean literals,
and `P` and `Q` are subkinding judgments between kinds with different head constructors, or
between `*` and `**`. -/
local macro "kind_le_leaf" : tactic =>
  `(tactic| (constructor <;> constructor <;> intro h <;>
              first | rfl | (cases h; done) | constructor))

theorem Kind.le_ge_iff (κ₁ : Kind) :
    ∀ κ₂, (κ₁.le κ₂ = true ↔ κ₁ ≤ κ₂) ∧ (κ₁.ge κ₂ = true ↔ κ₂ ≤ κ₁) := by
  induction κ₁ with
  | star | starPlus => intro κ₂; cases κ₂ <;> simp only [Kind.le, Kind.ge] <;> kind_le_leaf
  | arrow κ ρ ih₁ ih₂ =>
    intro κ₂
    cases κ₂ with
    | arrow κ' ρ' =>
      simp only [Kind.le, Kind.ge, Bool.and_eq_true, (ih₁ κ').1, (ih₁ κ').2, (ih₂ ρ').1,
        (ih₂ ρ').2]
      refine ⟨⟨fun ⟨h₁, h₂⟩ => .arrow h₁ h₂, fun h => ?_⟩,
              ⟨fun ⟨h₁, h₂⟩ => .arrow h₁ h₂, fun h => ?_⟩⟩ <;>
        cases h <;> constructor <;> assumption
    | _ => simp only [Kind.le, Kind.ge] <;> kind_le_leaf
  | all x q κ ih =>
    intro κ₂
    cases κ₂ with
    | all y q' κ' =>
      simp only [Kind.le, Kind.ge, Bool.and_eq_true, IdxSort.le_iff, (ih κ').1, (ih κ').2]
      refine ⟨⟨fun ⟨h₁, h₂⟩ => .all h₁ h₂, fun h => ?_⟩,
              ⟨fun ⟨h₁, h₂⟩ => .all h₁ h₂, fun h => ?_⟩⟩ <;>
        cases h <;> constructor <;> assumption
    | _ => simp only [Kind.le, Kind.ge] <;> kind_le_leaf
  | imp φ κ ih =>
    intro κ₂
    cases κ₂ with
    | imp φ' κ' =>
      simp only [Kind.le, Kind.ge, Bool.and_eq_true, decide_eq_true_eq, (ih κ').1, (ih κ').2]
      refine ⟨⟨fun ⟨h₁, h₂⟩ => h₁ ▸ .imp h₂, fun h => ?_⟩,
              ⟨fun ⟨h₁, h₂⟩ => h₁ ▸ .imp h₂, fun h => ?_⟩⟩ <;>
        cases h <;> exact ⟨rfl, ‹_›⟩
    | _ => simp only [Kind.le, Kind.ge] <;> kind_le_leaf

theorem Kind.le_iff {κ₁ κ₂ : Kind} : κ₁.le κ₂ = true ↔ κ₁ ≤ κ₂ := (κ₁.le_ge_iff κ₂).1

instance : DecidableRel (α := Kind) (· ≤ ·) := fun _ _ => decidable_of_iff _ Kind.le_iff

theorem Ctx.entails_iff {Ω : Ctx} {φ : Formula} : Ω.entails φ = true ↔ Ω.Entails φ := by
  simp [Ctx.entails]

theorem checkArgs_ok_iff {Δ : PCtx} {Ω : Ctx} {α : PredApp} :
    ∀ {es : List Atom} {cs : List StrSort},
    checkArgs Δ Ω α es cs = .ok () ↔
      Forall₂ (fun e c => ∃ d, e.sortIn Δ Ω = some (.str d) ∧ d ≤ c) es cs
  | [], [] => by simp only [checkArgs, Except.pure_eq_ok, true_iff]; exact .nil
  | [], _ :: _ => by simp only [checkArgs]; simp only [Except.throw_ne_ok, false_iff]; nofun
  | _ :: _, [] => by simp only [checkArgs]; simp only [Except.throw_ne_ok, false_iff]; nofun
  | e :: es, c :: cs => by
    have arg_str {d} (h' : Forall₂ (fun e c => ∃ d, e.sortIn Δ Ω = some (.str d) ∧ d ≤ c)
        (e :: es) (c :: cs)) (h : e.sortIn Δ Ω = some (.str d)) :
        d ≤ c ∧ Forall₂ (fun e c => ∃ d, e.sortIn Δ Ω = some (.str d) ∧ d ≤ c) es cs := by
      cases h' with
      | cons h₁ h₂ =>
        obtain ⟨d', hd', hle⟩ := h₁
        rw [h] at hd'; cases hd'; exact ⟨hle, h₂⟩
    cases h : e.sortIn Δ Ω with
    | none =>
      simp only [checkArgs, h, Except.bind_eq_ok, Except.throw_ne_ok, false_and, exists_false,
        false_iff]
      intro h'; cases h' with | cons h₁ _ => obtain ⟨_, hd, -⟩ := h₁; simp [h] at hd
    | some q =>
      cases q with
      | str d =>
        simp only [checkArgs, h, Except.bind_eq_ok, exists_unit, ensure_eq_ok, StrSort.le_iff,
          checkArgs_ok_iff]
        constructor
        · rintro ⟨h₁, h₂⟩; exact .cons ⟨d, h, h₁⟩ h₂
        · intro h'; exact arg_str h' h
      | pred S =>
        simp only [checkArgs, h, Except.bind_eq_ok, Except.throw_ne_ok, false_and, exists_false,
          false_iff]
        intro h'; cases h' with | cons h₁ _ => obtain ⟨_, hd, -⟩ := h₁; simp [h] at hd

theorem checkReqs_ok_iff {Δ : PCtx} {Ω : Ctx} {α : PredApp} : ∀ {rs : List PredApp},
    checkReqs Δ Ω α rs = .ok () ↔ ∀ r ∈ rs, Ω.Entails (.app (r.inst α.args))
  | [] => by simp [checkReqs]
  | r :: rs => by
    simp only [checkReqs, Except.bind_eq_ok, exists_unit, ensure_eq_ok, Ctx.entails_iff,
      checkReqs_ok_iff, List.mem_cons, forall_eq_or_imp]

theorem checkFormula_ok_iff {Δ : PCtx} {Ω : Ctx} :
    ∀ {φ : Formula}, checkFormula Δ Ω φ = .ok () ↔ WfFormula Δ Ω φ
  | .true => by simp only [checkFormula, Except.pure_eq_ok, true_iff]; exact .true
  | .app α => by
    cases h : α.head.sortIn Δ Ω with
    | some q =>
      cases q with
      | pred S =>
        simp only [checkFormula, h, Except.bind_eq_ok, Except.pure_eq_ok, exists_unit,
          exists_eq_left', ensure_eq_ok, checkArgs_ok_iff, checkReqs_ok_iff]
        constructor
        · rintro ⟨-, hargs, hreqs⟩; exact .app h hargs hreqs
        · intro h'
          cases h' with
          | app hS hargs hreqs =>
            rw [h] at hS; cases hS
            refine ⟨?_, hargs, hreqs⟩
            simp [hargs.length_eq, PredSig.sorts, PredSig.arity]
      | str c =>
        simp only [checkFormula, h, Except.bind_eq_ok, Except.throw_ne_ok, false_and,
          exists_false, false_iff]
        intro h'; cases h' with | app hS _ _ => simp [h] at hS
    | none =>
      simp only [checkFormula, h, Except.bind_eq_ok, Except.throw_ne_ok, false_and, exists_false,
        false_iff]
      intro h'; cases h' with | app hS _ _ => simp [h] at hS

theorem checkHyps_ok_iff {Δ : PCtx} :
    ∀ {Ω : Ctx} {φs : List Formula}, checkHyps Δ Ω φs = .ok () ↔ WfHyps Δ Ω φs
  | _, [] => by simp only [checkHyps, Except.pure_eq_ok, true_iff]; exact .nil
  | _, φ :: φs => by
    simp only [checkHyps, Except.bind_eq_ok, exists_unit, checkFormula_ok_iff, checkHyps_ok_iff]
    constructor
    · rintro ⟨h₁, h₂⟩; exact .cons h₁ h₂
    · intro h; cases h with | cons h₁ h₂ => exact ⟨h₁, h₂⟩

theorem checkSort_ok_iff {Δ : PCtx} {Ω : Ctx} :
    ∀ {q : IdxSort}, checkSort Δ Ω q = .ok () ↔ WfSort Δ Ω q
  | .str _ => by
    simp only [checkSort, checkStrSort_ok_iff]
    exact ⟨.str, fun h => by cases h; assumption⟩
  | .pred S => by
    simp only [checkSort, within_eq_ok, Except.bind_eq_ok, exists_unit, checkHyps_ok_iff,
      ensure_eq_ok, checkStrSorts_ok_iff]
    constructor
    · rintro ⟨h₀, h₁, h₂⟩; exact .pred h₀ h₁ h₂
    · intro h; cases h with | pred h₀ h₁ h₂ => exact ⟨h₀, h₁, h₂⟩

theorem checkCtx_ok_iff {Δ : PCtx} : ∀ {Ω : Ctx}, checkCtx Δ Ω = .ok () ↔ WfCtx Δ Ω
  | [] => by simp only [checkCtx, Except.pure_eq_ok, true_iff]; exact .nil
  | .var _ _ :: _ => by
    simp only [checkCtx, Except.bind_eq_ok, exists_unit, within_eq_ok, checkCtx_ok_iff,
      checkSort_ok_iff]
    constructor
    · rintro ⟨h₁, h₂⟩; exact .var h₁ h₂
    · intro h; cases h with | var h₁ h₂ => exact ⟨h₁, h₂⟩
  | .hyp _ :: _ => by
    simp only [checkCtx, Except.bind_eq_ok, exists_unit, checkCtx_ok_iff, checkFormula_ok_iff]
    constructor
    · rintro ⟨h₁, h₂⟩; exact .hyp h₁ h₂
    · intro h; cases h with | hyp h₁ h₂ => exact ⟨h₁, h₂⟩

theorem checkKind_ok_iff {Δ : PCtx} :
    ∀ {Ω : Ctx} {κ : Kind}, checkKind Δ Ω κ = .ok () ↔ WfKind Δ Ω κ
  | _, .star => by simp only [checkKind, Except.pure_eq_ok, true_iff]; exact .star
  | _, .starPlus => by simp only [checkKind, Except.pure_eq_ok, true_iff]; exact .starPlus
  | _, .arrow κ ρ => by
    simp only [checkKind, Except.bind_eq_ok, exists_unit, checkKind_ok_iff]
    constructor
    · rintro ⟨h₁, h₂⟩; exact .arrow h₁ h₂
    · intro h; cases h with | arrow h₁ h₂ => exact ⟨h₁, h₂⟩
  | _, .all x q κ => by
    simp only [checkKind, Except.bind_eq_ok, exists_unit, checkSort_ok_iff, checkKind_ok_iff]
    constructor
    · rintro ⟨h₁, h₂⟩; exact .all h₁ h₂
    · intro h; cases h with | all h₁ h₂ => exact ⟨h₁, h₂⟩
  | _, .imp φ κ => by
    simp only [checkKind, Except.bind_eq_ok, exists_unit, checkFormula_ok_iff, checkKind_ok_iff]
    constructor
    · rintro ⟨h₁, h₂⟩; exact .imp h₁ h₂
    · intro h; cases h with | imp h₁ h₂ => exact ⟨h₁, h₂⟩

theorem discharge_ok_iff {Δ : PCtx} {Ω : Ctx} :
    ∀ {κ κ' : Kind}, discharge Δ Ω κ = .ok κ' ↔ Discharge Ω κ κ'
  | .imp φ κ, κ' => by
    simp only [discharge, Except.bind_eq_ok, exists_unit, ensure_eq_ok, Ctx.entails_iff,
      discharge_ok_iff]
    constructor
    · rintro ⟨h₁, h₂⟩; exact .prf h₁ h₂
    · intro h
      cases h with
      | prf h₁ h₂ => exact ⟨h₁, h₂⟩
      | done h => simp [Kind.isImp] at h
  | .star, _ | .starPlus, _ | .arrow _ _, _ | .all _ _ _, _ => by
    simp only [discharge, Except.pure_eq_ok]
    constructor
    · rintro rfl; exact .done rfl
    · intro h; cases h; rfl

/-! ## Kinding -/

theorem kindOfFields_ok_iff {Δ : PCtx} {Ω : Ctx} {Γ : KCtx} :
    ∀ {fs : List (String × Ty)} {κs : List Kind},
    kindOfFields Δ Ω Γ fs = .ok κs ↔
      Forall₂ (fun f κ => kindOf Δ Ω Γ f.2 = .ok κ ∧ κ ≤ .star) fs κs
  | [], κs => by
    simp only [kindOfFields, Except.pure_eq_ok]
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | (l, τ) :: fs, κs => by
    simp only [kindOfFields, Except.bind_eq_ok, within_eq_ok, exists_unit, ensure_eq_ok,
      Kind.le_iff, Except.pure_eq_ok, kindOfFields_ok_iff]
    constructor
    · rintro ⟨κ, h₁, h₂, κs', h₃, rfl⟩; exact .cons ⟨h₁, h₂⟩ h₃
    · intro h; cases h with | cons h₁ h₂ => exact ⟨_, h₁.1, h₁.2, _, h₂, rfl⟩

/-- The kind that the checker computes for a field (or `*` if there is none). Used to build the
function `k` in rule `K-Node`. -/
private def fieldKind (Δ : PCtx) (Ω : Ctx) (Γ : KCtx) (f : String × Ty) : Kind :=
  match kindOf Δ Ω Γ f.2 with
  | .ok κ => κ
  | .error _ => .star

private theorem forall₂_fieldKind {Δ : PCtx} {Ω : Ctx} {Γ : KCtx} {P : Kind → Prop} :
    ∀ {fs : List (String × Ty)} {κs : List Kind},
    Forall₂ (fun f κ => kindOf Δ Ω Γ f.2 = .ok κ ∧ P κ) fs κs →
      fs.map (fieldKind Δ Ω Γ) = κs ∧
      ∀ f ∈ fs, kindOf Δ Ω Γ f.2 = .ok (fieldKind Δ Ω Γ f) ∧ P (fieldKind Δ Ω Γ f)
  | [], [], .nil => ⟨rfl, nofun⟩
  | f :: fs, κ :: κs, .cons ⟨h₁, h₂⟩ h₃ => by
    have hf : fieldKind Δ Ω Γ f = κ := by simp [fieldKind, h₁]
    obtain ⟨ih₁, ih₂⟩ := forall₂_fieldKind h₃
    refine ⟨by simp [hf, ih₁], ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [hf]; exact ⟨h₁, h₂⟩
    · exact ih₂ g hg

private theorem forall₂_map_of_forall {R : α → β → Prop} {g : α → β} :
    ∀ {as : List α}, (∀ a ∈ as, R a (g a)) → Forall₂ R as (as.map g)
  | [], _ => .nil
  | a :: as, h => .cons (h a (by simp)) (forall₂_map_of_forall fun a' ha' => h a' (by simp [ha']))

theorem StrSort.allSeparate_iff : ∀ {cs : List StrSort},
    StrSort.allSeparate cs = true ↔ cs.Pairwise (fun c d => c.separate d = true)
  | [] => by simp [StrSort.allSeparate]
  | _ :: cs => by simp [StrSort.allSeparate, StrSort.allSeparate_iff (cs := cs)]

mutual
theorem checkClause_ok_iff {Δ : PCtx} :
    ∀ {Ω : Ctx} {ψ : Clause}, checkClause Δ Ω ψ = .ok () ↔ WfClause Δ Ω ψ
  | _, .holds _ => by
    simp only [checkClause, checkFormula_ok_iff]
    exact ⟨.holds, fun h => by cases h; assumption⟩
  | Ω, .cases e bs => by
    cases h : e.sortIn Δ Ω with
    | none =>
      simp only [checkClause, h, Except.bind_eq_ok, Except.throw_ne_ok, false_and, exists_false,
        false_iff]
      intro h'; cases h' with | cases he => simp [h] at he
    | some q =>
      cases q with
      | pred S =>
        simp only [checkClause, h, Except.bind_eq_ok, Except.throw_ne_ok, false_and, exists_false,
          false_iff]
        intro h'; cases h' with | cases he => simp [h] at he
      | str c =>
        simp only [checkClause, h, Except.bind_eq_ok, exists_unit, ensure_eq_ok,
          checkStrSorts_ok_iff, StrSort.allSeparate_iff, StrSort.le_iff,
          checkBranches_ok_iff (bs := bs), List.forall_mem_map]
        constructor
        · rintro ⟨h₁, h₂, h₃, h₄⟩; exact .cases h h₁ h₂ h₃ h₄
        · intro h'
          cases h' with
          | cases he h₁ h₂ h₃ h₄ =>
            rw [h] at he; cases he
            exact ⟨h₁, h₂, h₃, h₄⟩
theorem checkClauses_ok_iff {Δ : PCtx} :
    ∀ {Ω : Ctx} {ψs : List Clause}, checkClauses Δ Ω ψs = .ok () ↔ WfClauses Δ Ω ψs
  | _, [] => by simp only [checkClauses, Except.pure_eq_ok, true_iff]; exact .nil
  | _, ψ :: ψs => by
    simp only [checkClauses, Except.bind_eq_ok, exists_unit, checkClause_ok_iff (ψ := ψ),
      checkClauses_ok_iff (ψs := ψs)]
    exact ⟨fun ⟨h₁, h₂⟩ => .cons h₁ h₂, fun h => by cases h with | cons h₁ h₂ => exact ⟨h₁, h₂⟩⟩
theorem checkBranches_ok_iff {Δ : PCtx} :
    ∀ {Ω : Ctx} {bs : List (Branch Clause)}, checkBranches Δ Ω bs = .ok () ↔
      ∀ b ∈ bs, WfClauses Δ (.var b.x (.str b.c) :: Ω) b.body
  | _, [] => by simp [checkBranches]
  | _, ⟨x, c, ψs⟩ :: bs => by
    simp only [checkBranches, Except.bind_eq_ok, exists_unit, within_eq_ok,
      checkClauses_ok_iff (ψs := ψs), checkBranches_ok_iff (bs := bs), List.forall_mem_cons]
end

theorem checkRoot_ok_iff {Δ : PCtx} {Ω : Ctx} {loc : String} :
    ∀ {r : Option (Root (List Clause))}, checkRoot Δ Ω loc r = .ok () ↔ Root.Wf Δ Ω r
  | none => by simp [checkRoot, Root.Wf]
  | some ⟨x, c, φ, b⟩ => by
    simp only [checkRoot, Root.Wf, within_eq_ok, Except.bind_eq_ok, exists_unit,
      checkStrSort_ok_iff, checkClauses_ok_iff]

theorem Family.separate_iff {G α : Type} {ls : List String} {Fs : List (Family G α)} :
    Family.separate ls Fs = true ↔ Family.Separate ls Fs := by
  simp [Family.separate, Family.Separate, StrSort.allApart_iff]

theorem kindOfFams_ok_iff {Δ : PCtx} {Ω : Ctx} {Γ : KCtx} :
    ∀ {Fs : List (Family Formula Ty)},
    kindOfFams Δ Ω Γ Fs = .ok () ↔
      ∀ F ∈ Fs, F.c.Wf ∧ WfHyps Δ (.var F.x (.str F.c) :: Ω) F.guards ∧
        ∃ κ, kindOf Δ (Ctx.assume (.var F.x (.str F.c) :: Ω) F.guards) Γ.shift F.body = .ok κ ∧
          κ ≤ .star
  | [] => by simp [kindOfFams]
  | ⟨x, c, m, gs, τ⟩ :: Fs => by
    simp only [kindOfFams, Except.bind_eq_ok, within_eq_ok, exists_unit, ensure_eq_ok,
      Kind.le_iff, checkStrSort_ok_iff, checkHyps_ok_iff, kindOfFams_ok_iff, List.forall_mem_cons]
    constructor
    · rintro ⟨h₀, h₁, κ, h₂, h₃, h₄⟩; exact ⟨⟨h₀, h₁, κ, h₂, h₃⟩, h₄⟩
    · rintro ⟨⟨h₀, h₁, κ, h₂, h₃⟩, h₄⟩; exact ⟨h₀, h₁, κ, h₂, h₃, h₄⟩

/-- The kind that the checker computes for the value type of a key family (or `*` if there is
none). Used to build the function `kf` in rule `K-Node`. -/
private def famKind (Δ : PCtx) (Ω : Ctx) (Γ : KCtx) (F : Family Formula Ty) : Kind :=
  match kindOf Δ (Ctx.assume (.var F.x (.str F.c) :: Ω) F.guards) Γ.shift F.body with
  | .ok κ => κ
  | .error _ => .star

mutual

/-- **Soundness and completeness of the kind checker.** -/
theorem kindOf_ok_iff {Δ : PCtx} : ∀ (τ : Ty) (Ω : Ctx) (Γ : KCtx) (κ : Kind),
    kindOf Δ Ω Γ τ = .ok κ ↔ HasKind Δ Ω Γ τ κ
  | .var X, Ω, Γ, κ => by
    cases h : Γ.lookup X with
    | none =>
      simp only [kindOf, h, Except.throw_ne_ok, false_iff]
      intro h'; cases h' with | var h' => simp [h] at h'
    | some κ' =>
      simp only [kindOf, h, Except.pure_eq_ok]
      constructor
      · rintro rfl; exact .var h
      · intro h'; cases h' with | var h' => rw [h] at h'; cases h'; rfl
  | .node r fs Fs, Ω, Γ, κ => by
    simp only [kindOf, Except.bind_eq_ok, exists_unit, ensure_eq_ok, Except.pure_eq_ok,
      decide_eq_true_eq, kindOfFields_ok_iff, kindOfFams_ok_iff, checkRoot_ok_iff,
      Family.separate_iff]
    constructor
    · rintro ⟨hne, hr, hnd, κs, hκs, hFs, hsep, rfl⟩
      obtain ⟨hmap, hf⟩ := forall₂_fieldKind hκs
      rw [← hmap]
      have hF : ∀ F ∈ Fs, famKind Δ Ω Γ F ≤ .star ∧
          HasKind Δ (Ctx.assume (.var F.x (.str F.c) :: Ω) F.guards) Γ.shift F.body
            (famKind Δ Ω Γ F) := by
        intro F hF
        obtain ⟨_, _, κ', hk, hle⟩ := hFs F hF
        have : famKind Δ Ω Γ F = κ' := by simp [famKind, hk]
        rw [this]
        exact ⟨hle, ((kindOf_ok_iff_fams Fs) F hF _ _ _).mp hk⟩
      exact .node (kf := famKind Δ Ω Γ) hne hr hnd
        (fun f hf' => ((kindOf_ok_iff_fields fs Ω Γ) f hf' _).mp (hf f hf').1)
        (fun f hf' => (hf f hf').2)
        (fun F hF' => ⟨(hFs F hF').1, (hFs F hF').2.1⟩)
        (fun F hF' => (hF F hF').2) (fun F hF' => (hF F hF').1) hsep
    · intro h
      cases h with
      | node hne hr hnd hk hle hFwf hFk hFle hsep =>
        exact ⟨hne, hr, hnd, _, forall₂_map_of_forall fun f hf =>
          ⟨((kindOf_ok_iff_fields fs Ω Γ) f hf _).mpr (hk f hf), hle f hf⟩,
          fun F hF => ⟨(hFwf F hF).1, (hFwf F hF).2, _,
            ((kindOf_ok_iff_fams Fs) F hF _ _ _).mpr (hFk F hF), hFle F hF⟩, hsep, rfl⟩
  | .ilam x q τ, Ω, Γ, κ => by
    simp only [kindOf, Except.bind_eq_ok, exists_unit, Except.pure_eq_ok, checkSort_ok_iff,
      kindOf_ok_iff τ]
    constructor
    · rintro ⟨h₁, κ', h₂, rfl⟩; exact .ilam h₁ h₂
    · intro h; cases h with | ilam h₁ h₂ => exact ⟨h₁, _, h₂, rfl⟩
  | .plam φ τ, Ω, Γ, κ => by
    simp only [kindOf, Except.bind_eq_ok, exists_unit, Except.pure_eq_ok, checkFormula_ok_iff,
      kindOf_ok_iff τ]
    constructor
    · rintro ⟨h₁, κ', h₂, rfl⟩; exact .plam h₁ h₂
    · intro h; cases h with | plam h₁ h₂ => exact ⟨h₁, _, h₂, rfl⟩
  | .tlam X κ τ, Ω, Γ, κ₀ => by
    simp only [kindOf, Except.bind_eq_ok, exists_unit, Except.pure_eq_ok, checkKind_ok_iff,
      kindOf_ok_iff τ]
    constructor
    · rintro ⟨h₁, ρ, h₂, rfl⟩; exact .tlam h₁ h₂
    · intro h; cases h with | tlam h₁ h₂ => exact ⟨h₁, _, h₂, rfl⟩
  | .tapp τ σ, Ω, Γ, ρ => by
    simp only [kindOf, Except.bind_eq_ok, kindOf_ok_iff τ, kindOf_ok_iff σ]
    constructor
    · rintro ⟨κτ, h₁, κσ, h₂, h₃⟩
      cases κτ with
      | arrow κ ρ' =>
        simp only [Except.bind_eq_ok, exists_unit, ensure_eq_ok, Kind.le_iff,
          Except.pure_eq_ok] at h₃
        obtain ⟨h₃, rfl⟩ := h₃
        exact .tapp h₁ h₂ h₃
      | _ => simp at h₃
    · intro h
      cases h with
      | tapp h₁ h₂ h₃ => exact ⟨_, h₁, _, h₂, by simp [Kind.le_iff.mpr h₃]⟩
  | .iapp τ e, Ω, Γ, κ => by
    simp only [kindOf, Except.bind_eq_ok, kindOf_ok_iff τ]
    constructor
    · rintro ⟨κτ, h₁, h₂⟩
      cases κτ with
      | all x q κ' =>
        cases he : e.sortIn Δ Ω with
        | none => simp [he] at h₂
        | some q' =>
          simp only [he, Except.bind_eq_ok, Except.pure_eq_ok, exists_eq_left', exists_unit,
            ensure_eq_ok, IdxSort.le_iff, within_eq_ok, discharge_ok_iff] at h₂
          obtain ⟨h₂, h₃⟩ := h₂
          exact .iapp h₁ he h₂ h₃
      | _ => simp at h₂
    · intro h
      cases h with
      | iapp h₁ he hle hd =>
        exact ⟨_, h₁, by simp [he, IdxSort.le_iff.mpr hle, discharge_ok_iff.mpr hd]⟩
  | .tlet X τ σ, Ω, Γ, ρ => by
    simp only [kindOf, Except.bind_eq_ok, within_eq_ok, kindOf_ok_iff τ, kindOf_ok_iff σ]
    constructor
    · rintro ⟨κ, h₁, h₂⟩; exact .tlet h₁ h₂
    · intro h; cases h with | tlet h₁ h₂ => exact ⟨_, h₁, h₂⟩

/-- `kindOf_ok_iff` for the types of the fields of a record. -/
theorem kindOf_ok_iff_fields {Δ : PCtx} : ∀ (fs : List (String × Ty)) (Ω : Ctx) (Γ : KCtx),
    ∀ f ∈ fs, ∀ κ, kindOf Δ Ω Γ f.2 = .ok κ ↔ HasKind Δ Ω Γ f.2 κ
  | [], _, _, _, hf, _ => nomatch hf
  | (_, τ) :: fs, Ω, Γ, f, hf, κ => by
    rcases List.mem_cons.mp hf with rfl | hf
    · exact kindOf_ok_iff τ Ω Γ κ
    · exact kindOf_ok_iff_fields fs Ω Γ f hf κ

/-- `kindOf_ok_iff` for the value types of the key families of a node type. -/
theorem kindOf_ok_iff_fams {Δ : PCtx} : ∀ (Fs : List (Family Formula Ty)),
    ∀ F ∈ Fs, ∀ Ω Γ κ, kindOf Δ Ω Γ F.body = .ok κ ↔ HasKind Δ Ω Γ F.body κ
  | [], _, hF, _, _, _ => nomatch hF
  | ⟨_, _, _, _, τ⟩ :: Fs, F, hF, Ω, Γ, κ => by
    rcases List.mem_cons.mp hF with rfl | hF
    · exact kindOf_ok_iff τ Ω Γ κ
    · exact kindOf_ok_iff_fams Fs F hF Ω Γ κ

end

/-- Kinds are unique. -/
theorem HasKind.unique {Δ : PCtx} {Ω : Ctx} {Γ : KCtx} {τ : Ty} {κ₁ κ₂ : Kind}
    (h₁ : HasKind Δ Ω Γ τ κ₁) (h₂ : HasKind Δ Ω Γ τ κ₂) : κ₁ = κ₂ := by
  rw [← kindOf_ok_iff] at h₁ h₂
  rw [h₁] at h₂
  cases h₂; rfl

theorem checkDecls_ok_iff : ∀ {Δ ds : PCtx}, checkDecls Δ ds = .ok () ↔ WfDecls Δ ds
  | _, [] => by simp only [checkDecls, Except.pure_eq_ok, true_iff]; exact .nil
  | _, (_, _) :: _ => by
    simp only [checkDecls, Except.bind_eq_ok, exists_unit, within_eq_ok, checkSort_ok_iff,
      checkDecls_ok_iff]
    constructor
    · rintro ⟨h₁, h₂⟩; exact .cons h₁ h₂
    · intro h; cases h with | cons h₁ h₂ => exact ⟨h₁, h₂⟩

theorem checkPCtx_ok_iff {Δ : PCtx} : checkPCtx Δ = .ok () ↔ WfPCtx Δ := checkDecls_ok_iff

theorem checkSchema_ok_iff {S : Schema} {κ : Kind} :
    checkSchema S = .ok κ ↔ WfPCtx S.preds ∧ HasKind S.preds [] [] S.body κ ∧ κ ≤ .star := by
  simp only [checkSchema, Except.bind_eq_ok, exists_unit, ensure_eq_ok, Kind.le_iff,
    Except.pure_eq_ok, checkPCtx_ok_iff, kindOf_ok_iff]
  constructor
  · rintro ⟨h₀, κ', h₁, h₂, rfl⟩; exact ⟨h₀, h₁, h₂⟩
  · rintro ⟨h₀, h₁, h₂⟩; exact ⟨h₀, κ, h₁, h₂, rfl⟩

theorem isSchema_iff {S : Schema} : isSchema S = true ↔ IsSchema S := by
  unfold isSchema IsSchema
  cases h : checkSchema S with
  | error _ =>
    simp only [Bool.false_eq_true, false_iff, not_and, not_exists]
    intro h₀ κ h₁ h₂
    have := checkSchema_ok_iff.mpr ⟨h₀, h₁, h₂⟩
    rw [h] at this; cases this
  | ok κ =>
    have ⟨h₀, h₁, h₂⟩ := checkSchema_ok_iff.mp h
    simpa using ⟨h₀, κ, h₁, h₂⟩

/-! ## Decidability -/

private theorem isOk_unit_iff {x : Except String Unit} : x.isOk = true ↔ x = .ok () := by
  cases x <;> simp [Except.isOk, Except.toBool]

instance (Δ : PCtx) (Ω : Ctx) (φ : Formula) : Decidable (WfFormula Δ Ω φ) :=
  decidable_of_iff _ (isOk_unit_iff.trans checkFormula_ok_iff)

instance (Δ : PCtx) (Ω : Ctx) (q : IdxSort) : Decidable (WfSort Δ Ω q) :=
  decidable_of_iff _ (isOk_unit_iff.trans checkSort_ok_iff)

instance (Δ : PCtx) (Ω : Ctx) (κ : Kind) : Decidable (WfKind Δ Ω κ) :=
  decidable_of_iff _ (isOk_unit_iff.trans checkKind_ok_iff)

/-- Decides `Δ; Ω | Γ ⊢ τ : κ`. -/
def hasKind (Δ : PCtx) (Ω : Ctx) (Γ : KCtx) (τ : Ty) (κ : Kind) : Bool :=
  match kindOf Δ Ω Γ τ with
  | .ok κ' => decide (κ' = κ)
  | .error _ => false

theorem hasKind_iff {Δ : PCtx} {Ω : Ctx} {Γ : KCtx} {τ : Ty} {κ : Kind} :
    hasKind Δ Ω Γ τ κ = true ↔ HasKind Δ Ω Γ τ κ := by
  rw [← kindOf_ok_iff, hasKind]
  cases kindOf Δ Ω Γ τ <;> simp

instance (Δ : PCtx) (Ω : Ctx) (Γ : KCtx) (τ : Ty) (κ : Kind) : Decidable (HasKind Δ Ω Γ τ κ) :=
  decidable_of_iff _ hasKind_iff

instance (Δ : PCtx) (Ω : Ctx) : Decidable (WfCtx Δ Ω) :=
  decidable_of_iff _ (isOk_unit_iff.trans checkCtx_ok_iff)

instance (Δ : PCtx) : Decidable (WfPCtx Δ) :=
  decidable_of_iff _ (isOk_unit_iff.trans checkPCtx_ok_iff)

instance (S : Schema) : Decidable (IsSchema S) := decidable_of_iff _ isSchema_iff

/-! ## Proofs by evaluation

The `schema` command of `SchemaTypes.Surface.DSL` proves that a schema is well kinded by applying
these lemmas to `Eq.refl true`. The kernel then evaluates the checker to confirm the hypothesis.
-/

theorem HasKind.of_check {Δ : PCtx} {Ω : Ctx} {Γ : KCtx} {τ : Ty} {κ : Kind}
    (h : hasKind Δ Ω Γ τ κ = true) : HasKind Δ Ω Γ τ κ :=
  hasKind_iff.mp h

theorem IsSchema.of_hasKind {S : Schema} {κ : Kind} (hctx : (checkPCtx S.preds).isOk = true)
    (h : HasKind S.preds [] [] S.body κ) (hle : κ.le .star = true) : IsSchema S :=
  ⟨checkPCtx_ok_iff.mp (isOk_unit_iff.mp hctx), κ, h, Kind.le_iff.mp hle⟩

end SchemaTypes.Surface
