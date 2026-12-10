import SchemaTypes

/-!
# A secondary index, and the functional dependency that keeps it honest

`Orders` stores each order with its customer, and a *secondary index* of the orders by customer:
`^ordersByCust(c,o)` exists exactly when `o` is an order of `c`. The predicate `OrderCust(o, c)`
ties the two together. The record of an order stores a customer `c` with `OrderCust(o, c)`, and
the index has an entry at `(c, o)` exactly when `OrderCust(o, c)` (the total reading).

That alone does not make the index agree with the orders: `OrderCust` might relate an order to two
customers, one stored in the order and both in the index. `OrdersNoFD` is the schema without the
functional dependency, and the database `stale`, whose index lists the order `o1` under both
`alice` and `bob`, conforms to it (`stale_conforms_without_fd`).

The functional dependency `where o -> c` says that an order has at most one customer
(`cust_unique`). With it, the index is sound: an entry `^ordersByCust(c,o)` means that the customer
of `o` is `c` (`index_sound`), and `stale` conforms to `Orders` under no interpretation of the
predicates (`stale_not_conforms`).

The dependency also constrains the functions that change the database. `REASSIGN(o,d,c)` moves the
order `o` from the customer `d` to the customer `c`. Its specification removes `(o, d)` from
`OrderCust` and adds `(o, c)`, and `reassign_meets` proves that the function meets it. The proof
uses the dependency twice: to show that the new relation has it, and to show that the index has no
entry at `(c, o)` before the `SET`. A specification that adds `(o, c)` without removing `(o, d)`
cannot be met by any function (`forgetful_unmeetable`), because the dependency would fail; so the
specification must say that the old pair goes, and the function must then `KILL` the old index
entry.
-/

namespace Examples.OrderIndex

open SchemaTypes SchemaTypes.Surface SchemaTypes.Surface.DSL SchemaTypes.MUMPS SchemaTypes.MUMPS.Spec

/-- Orders, each with one customer, and a secondary index of the orders by customer. -/
schema Orders :=
  predicates
    OrderId(o : str)
    OrderCust(o : str, c : str | OrderId(o)) where o -> c
  end
  in {
    orders : { [o : str] OrderId(o) : { cust : { c : str | OrderCust(o, c) } } },
    ordersByCust : { [c, o : str] OrderId(o), OrderCust(o, c) : "*" }
  }

-- The `schema` command proved that both predicates are observable: `OrderCust` is read off the
-- index.
/-- info: Examples.OrderIndex.Orders.observable : Orders.observable = true -/
#guard_msgs in
#check Orders.observable

/--
info: OrderId at ^orders(o)
OrderCust at ^ordersByCust(c,o)
-/
#guard_msgs in
#eval (List.range 2).forM fun i => IO.println (Orders.showLocation i)

-- The printer shows the dependency after the signature.
/--
info: predicates OrderId(o : str) OrderCust(o : str, c : str | OrderId(o)) where o -> c end { orders : { [o : str] OrderId(o) : { cust : { c : str | OrderCust(o, c) } } }, ordersByCust : { [c : str, o : str] OrderId(o), OrderCust(o, c) : "*" } }
-/
#guard_msgs in
#eval IO.println (toString Orders)

/-! ## The dependency -/

theorem idx_orderId : Orders.predIdx "OrderId" = some 0 := by decide
theorem idx_orderCust : Orders.predIdx "OrderCust" = some 1 := by decide

section

variable {ρ : Interp} (hρ : ρ.Sat Orders.preds)
include hρ

/-- An order has at most one customer: this is the dependency `o -> c`. -/
theorem cust_unique {o c c' : String} (h₁ : ρ.get 1 [o, c]) (h₂ : ρ.get 1 [o, c']) : c = c' := by
  simpa using hρ.funDep (i := 1) rfl (fd := ⟨[0], [1]⟩) (by decide) h₁ h₂ (by simp)

/-- **Reading the index.** If the index lists the order `o` under the customer `c`, then `c` is
the customer of `o`. -/
theorem index_sound {glo : Instance} (hI : Orders.Conforms ρ glo) {c o : String}
    (h : glo.Active ["ordersByCust", c, o]) : glo ["orders", o, "cust"] = some c := by
  have hI' := (Orders.conforms_iff Orders.normalize_eq hρ glo).mp hI
  simp [Orders.normalForm] at hI'
  obtain ⟨-, -, ⟨-, -, hord⟩, -, -, hidx⟩ := hI'
  obtain ⟨-, hkeys, -⟩ := hidx c
  simp only [Instance.active_cons, Instance.active_nil] at h
  obtain ⟨-, h0, h1⟩ := hkeys o h
  obtain ⟨-, -, s, hs, h1'⟩ := hord o h0
  obtain rfl := cust_unique hρ h1' h1
  simpa using congrFun hs []

/-- A database whose index lists the order `o1` under two customers. -/
def stale : Instance :=
  ((Instance.empty.set ["orders", "o1", "cust"] "alice").set ["ordersByCust", "alice", "o1"] "*").set
    ["ordersByCust", "bob", "o1"] "*"

theorem stale_not_conforms : ¬ Orders.Conforms ρ stale := by
  intro hI
  have h := index_sound hρ hI (c := "bob") (o := "o1") ⟨[], "*", by simp [stale]⟩
  simp [stale] at h

end

/-! ## Without the dependency -/

/-- `Orders` without the dependency `o -> c`. -/
schema OrdersNoFD :=
  predicates
    OrderId(o : str)
    OrderCust(o : str, c : str | OrderId(o))
  end
  in {
    orders : { [o : str] OrderId(o) : { cust : { c : str | OrderCust(o, c) } } },
    ordersByCust : { [c, o : str] OrderId(o), OrderCust(o, c) : "*" }
  }

theorem stale_conforms_without_fd :
    OrdersNoFD.Conforms [(· = ["o1"]), fun ts => ts = ["o1", "alice"] ∨ ts = ["o1", "bob"]]
      stale := by
  rw [OrdersNoFD.conforms_iff OrdersNoFD.normalize_eq
    (by simp [Interp.Sat, OrdersNoFD, PredSig.sorts])]
  simp [OrdersNoFD.normalForm, stale]
  refine ⟨fun t ht => ?_, ⟨fun t ht => ?_, fun t ht => ?_, ⟨"alice", rfl, .inl rfl⟩⟩,
    fun t ht => ?_, fun t => ⟨fun u hu => ?_, by rintro (rfl | rfl) <;> simp⟩⟩
  · by_cases h₁ : t = "orders"
    · exact .inl h₁
    by_cases h₂ : t = "ordersByCust"
    · exact .inr h₂
    simp [h₁, h₂] at ht
  · by_cases h : t = "o1"
    · simp [h]
    simp [h] at ht
  · by_cases h : t = "cust"
    · exact h
    simp [h] at ht
  · by_cases h₁ : t = "alice"
    · simp [h₁]
    by_cases h₂ : t = "bob"
    · simp [h₂]
    simp [h₁, h₂] at ht
  · by_cases h₃ : u = "o1"
    · by_cases h₁ : t = "alice"
      · simp [h₁, h₃]
      by_cases h₂ : t = "bob"
      · simp [h₂, h₃]
      simp [h₁, h₂] at hu
    · by_cases h₁ : t = "alice"
      · simp [h₁, h₃] at hu
      by_cases h₂ : t = "bob"
      · simp [h₂, h₃] at hu
      simp [h₁, h₂] at hu

/-! ## Moving an order to another customer -/

/-- Move the order `o` from the customer `d` to the customer `c`. -/
mumps_func reassign := r#"
REASSIGN(o,d,c)
 KILL ^ordersByCust(d,o)
 SET ^orders(o,"cust")=c
 SET ^ordersByCust(c,o)="*"
 QUIT
"#

/-- The specification of `REASSIGN`. -/
mumps_spec reassignSpec for reassign := r#"
SPEC REASSIGN(o:str+,d:str+,c:str+) FOR Orders
 CASE moved
  REQUIRES OrderCust(o,d)
  REMOVES OrderCust(o,d)
  ADDS OrderCust(o,c)
  ENSURES ^orders(o,"cust")=c
"#

open reassignSpec

/-- The arguments of sort `str+` are not empty. -/
theorem args_nonempty {o d c : String} (h : ArgsAdmitted reassign reassignSpec.sorts [o, d, c]) :
    o ≠ "" ∧ d ≠ "" ∧ c ≠ "" := by
  refine ⟨(StrSort.admits_strPlus _).mp (h "o" .strPlus (by simp [reassignSpec]) o ?_),
    (StrSort.admits_strPlus _).mp (h "d" .strPlus (by simp [reassignSpec]) d ?_),
    (StrSort.admits_strPlus _).mp (h "c" .strPlus (by simp [reassignSpec]) c ?_)⟩ <;>
  simp [Func.argVals, reassign, bindArgs]

/-- The case `moved`. -/
theorem moved_holds : moved.Holds Orders reassign reassignSpec.sorts := by
  intro args ρ glo L hlen hsorts hρ hI hreq
  match args, hlen with
  | [o, d, c], _ =>
  simp [moved, Cond.Holds, Func.argVals, reassign, bindArgs, Expr.evalList, Expr.eval,
    idx_orderCust] at hreq
  obtain ⟨ho, hd, hc⟩ := args_nonempty hsorts
  have hI' := (Orders.conforms_iff Orders.normalize_eq hρ glo).mp hI
  simp [Orders.normalForm] at hI'
  obtain ⟨hroot, hkeys, ⟨ho0, hoKeys, hoAll⟩, hi0, hiKeys, hiAll⟩ := hI'
  have huniq := @cust_unique ρ hρ
  have hρ₀ := hρ
  simp only [Interp.Sat, Orders, Forall₂.right_cons_iff, Forall₂.right_nil_iff] at hρ₀
  obtain ⟨R0, _, rfl, -, R1, _, rfl, -, rfl⟩ := hρ₀
  simp [Case.apply, moved, Func.call, Func.argVals, reassign, exec, GRef.path, evalSubs, Expr.eval,
    Expr.evalList, bindArgs, Effect.apply, idx_orderCust, Cond.Holds, Term.val, ho, hd, hc,
    Interp.addTuple, Interp.removeTuple]
  simp only [Interp.get_cons_succ, Interp.get_cons_zero] at hreq hoKeys hoAll hiAll huniq
  have hR0o : R0 [o] := by
    have := ((hρ.get (i := 1) rfl).2.1 [o, d] hreq).2
    simpa [Orders] using this
  -- The new relation of `OrderCust` respects its signature. For the dependency `o -> c`: the
  -- only tuple with first component `o` is `(o, c)`, because `(o, d)` was the only one before.
  have hsat : Interp.Sat [R0, fun us => R1 us ∧ ¬us = [o, d] ∨ us = [o, c]] Orders.preds := by
    have h := hρ
    simp [Interp.Sat, Orders, PredSig.sorts, PredSig.Functional, FunDep.Holds, PredSig.Dom] at h ⊢
    obtain ⟨h₀, h₁, h₂⟩ := h
    refine ⟨h₀, ?_, ?_⟩
    · rintro ts (⟨hts, -⟩ | rfl)
      · exact h₁ ts hts
      · simpa using hR0o
    · -- an old tuple `(o, b)` other than `(o, d)` would contradict `o -> c`
      have hold : ∀ ts, Forall₂ (fun s c => StrSort.Admits c s) ts [.str, .str] → R1 ts →
          ¬ts = [o, d] → ts[0]? = some o → False := by
        intro ts hts hR hne h0
        simp only [Forall₂.right_cons_iff, Forall₂.right_nil_iff] at hts
        obtain ⟨a, _, rfl, -, b, _, rfl, -, rfl⟩ := hts
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
        subst h0
        exact hne (by rw [huniq hR hreq])
      rintro ts us hts hus (⟨hR, hne⟩ | rfl) (⟨hR', hne'⟩ | rfl) h0
      · exact h₂ ts us hts hus hR hR' h0
      · exact (hold ts hts hR hne (by simpa using h0)).elim
      · exact (hold us hus hR' hne' (by simpa using h0.symm)).elim
      · rfl
  refine ⟨hsat, ?_⟩
  rw [Orders.conforms_iff Orders.normalize_eq hsat]
  simp [Orders.normalForm]
  refine ⟨hroot, ?_, ⟨ho0, ?_, ?_⟩, hi0, ?_, fun t => ⟨?_, ?_, ?_⟩⟩
  · -- the top-level keys
    intro t ht
    by_cases h₁ : t = "orders"
    · exact .inl h₁
    by_cases h₂ : t = "ordersByCust"
    · exact .inr h₂
    simp [h₁, h₂] at ht
    exact hkeys t ht
  · -- the keys of `orders`
    intro t ht
    by_cases h : t = o
    · subst h; exact ⟨ho, hR0o⟩
    simp [h] at ht
    exact hoKeys t ht
  · -- each order; the order `o` has the new customer
    intro t ht0
    obtain ⟨hr, hk, s, hs, hR⟩ := hoAll t ht0
    by_cases h : t = o
    · subst h
      refine ⟨hr, fun u hu => ?_, c, by simp [hs], .inr ⟨rfl, rfl⟩⟩
      by_cases hu' : u = "cust"
      · exact hu'
      simp [hu'] at hu
      exact hk u hu
    · simp [h]
      exact ⟨hr, hk, s, hs, hR⟩
  · -- the keys of `ordersByCust`
    intro t ht
    by_cases h : t = c
    · subst h; exact hc
    simp [h] at ht
    obtain ⟨l, v, hv⟩ := ht
    exact hiKeys t ⟨l, v,
      Instance.apply_of_kill_apply (I := glo.sub "ordersByCust") (p := [d, o]) (l := t :: l) hv⟩
  · -- no value at `^ordersByCust(t)`
    simpa [Instance.kill, List.cons_prefix_cons] using (hiAll t).1
  · -- each entry of the index is a pair in `OrderCust`
    intro u hu
    by_cases hn : t = c ∧ u = o
    · obtain ⟨h₁, h₂⟩ := hn
      rw [h₁, h₂]
      exact ⟨ho, hR0o, .inr ⟨rfl, rfl⟩⟩
    have hu' : ((((glo.sub "ordersByCust").kill [d, o]).sub t).sub u).Nonempty := by
      by_cases h₁ : t = c
      · subst h₁
        have h₂ : u ≠ o := fun h => hn ⟨rfl, h⟩
        simpa [h₂] using hu
      · simpa [h₁] using hu
    -- it is not the entry that was killed
    have hk : ¬ (t = d ∧ u = o) := by
      rintro ⟨h₁, h₂⟩
      rw [h₁, h₂] at hu'
      simp at hu'
    obtain ⟨l, v, hv⟩ := hu'
    obtain ⟨h₁, h₂, h₃⟩ := (hiAll t).2.1 u ⟨l, v,
      Instance.apply_of_kill_apply (I := glo.sub "ordersByCust") (p := [d, o]) (l := t :: u :: l) hv⟩
    exact ⟨h₁, h₂, .inl ⟨h₃, fun h₄ h₅ => hk ⟨h₅, h₄⟩⟩⟩
  · -- each pair in `OrderCust` is an entry of the index
    intro u hu0 hu1
    by_cases hn : t = c ∧ u = o
    · obtain ⟨h₁, h₂⟩ := hn
      rw [h₁, h₂]
      -- the entry for `(c, o)` was empty before the `SET`: either it was killed (`c = d`), or `o`
      -- had the customer `d` and not `c`
      have hempty : (((glo.sub "ordersByCust").kill [d, o]).sub c).sub o = Instance.empty := by
        by_cases hcd : c = d
        · rw [hcd]; simp
        · simp only [Instance.sub_kill_cons_of_ne _ _ hcd]
          apply Instance.eq_empty_of_not_nonempty
          intro hne
          exact hcd (huniq ((hiAll c).2.1 o hne).2.2 hreq)
      simp [hempty]
    · have hold : ∀ {u'}, u' = u → R1 [u', t] → ¬(u' = o ∧ t = d) →
          ((((glo.sub "ordersByCust").kill [d, o]).set [c, o] "*").sub t).sub u =
            Instance.leaf "*" := by
        rintro u' rfl h₁ hk
        have := (hiAll t).2.2 u' hu0 h₁
        by_cases h₅ : t = c
        · subst h₅
          have h₆ : u' ≠ o := fun h => hn ⟨rfl, h⟩
          by_cases h₇ : t = d
          · subst h₇; simpa [h₆] using this
          · simpa [h₆, h₇] using this
        · by_cases h₇ : t = d
          · subst h₇
            have h₆ : u' ≠ o := fun h => hk ⟨h, rfl⟩
            simpa [h₅, h₆] using this
          · simpa [h₅, h₇] using this
      rcases hu1 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact hold rfl h₁ fun ⟨h₃, h₄⟩ => h₂ h₃ h₄
      · exact absurd ⟨h₂, h₁⟩ hn

theorem reassign_meets : reassign.Meets Orders reassignSpec := by
  intro c hc
  simp only [reassignSpec, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  exact moved_holds

/-! ## A specification that forgets the old customer -/

/-- A specification of `REASSIGN` that adds the new pair to `OrderCust` but does not remove the
old one. -/
mumps_spec forgetfulSpec for reassign := r#"
SPEC REASSIGN(o:str+,d:str+,c:str+) FOR Orders
 CASE moved
  REQUIRES OrderCust(o,d),d'=c
  ADDS OrderCust(o,c)
"#

/-- One order `o1`, of the customer `alice`. -/
def oneOrder : Instance :=
  (Instance.empty.set ["orders", "o1", "cust"] "alice").set ["ordersByCust", "alice", "o1"] "*"

theorem oneOrder_conforms : Orders.Conforms [(· = ["o1"]), (· = ["o1", "alice"])] oneOrder := by
  rw [Orders.conforms_iff Orders.normalize_eq (by
    simp [Interp.Sat, Orders, PredSig.sorts, PredSig.Functional, FunDep.Holds, PredSig.Dom]
    intros; subst_vars; rfl)]
  simp [Orders.normalForm, oneOrder]
  refine ⟨fun t ht => ?_, ⟨fun t ht => ?_, fun t ht => ?_⟩, fun t ht => ?_, fun t =>
    ⟨fun u hu => ?_, by rintro rfl; simp⟩⟩
  · by_cases h₁ : t = "orders"
    · exact .inl h₁
    by_cases h₂ : t = "ordersByCust"
    · exact .inr h₂
    simp [h₁, h₂] at ht
  · by_cases h : t = "o1"
    · simp [h]
    simp [h] at ht
  · by_cases h : t = "cust"
    · exact h
    simp [h] at ht
  · by_cases h : t = "alice"
    · simp [h]
    simp [h] at ht
  · by_cases h₁ : t = "alice"
    · by_cases h₂ : u = "o1"
      · simp [h₁, h₂]
      simp [h₁, h₂] at hu
    simp [h₁] at hu

/-- **No function meets `forgetfulSpec`.** After a call that moves `o1` from `alice` to `bob`,
`OrderCust` would hold of both `(o1, alice)` and `(o1, bob)`, against the dependency `o -> c`. So
a specification of a function that moves an order must say that the old pair is removed, and the
function must then remove the old entry from the index. -/
theorem forgetful_unmeetable (f : Func) (hf : f.params = ["o", "d", "c"]) :
    ¬ forgetfulSpec.moved.Holds Orders f forgetfulSpec.sorts := by
  intro h
  have hρ : Interp.Sat [(· = ["o1"]), (· = ["o1", "alice"])] Orders.preds := by
    simp [Interp.Sat, Orders, PredSig.sorts, PredSig.Functional, FunDep.Holds, PredSig.Dom]
    intros; subst_vars; rfl
  have hsorts : ArgsAdmitted f forgetfulSpec.sorts ["o1", "alice", "bob"] := by
    simp only [ArgsAdmitted, forgetfulSpec, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false]
    rintro x c (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) v hv <;>
      simp [Func.argVals, hf, bindArgs] at hv <;> simp [← hv]
  have hreq : ∀ φ ∈ forgetfulSpec.moved.requires,
      φ.Holds Orders (f.argVals ["o1", "alice", "bob"]) [(· = ["o1"]), (· = ["o1", "alice"])]
        oneOrder := by
    simp [forgetfulSpec.moved, Cond.Holds, Func.argVals, hf, bindArgs, Expr.evalList, Expr.eval,
      idx_orderCust, Term.val]
  obtain ⟨-, -, hsat, -⟩ := h ["o1", "alice", "bob"] _ oneOrder (fun _ => none) (by simp [hf])
    hsorts hρ oneOrder_conforms hreq
  simp [forgetfulSpec.moved, Case.apply, Effect.apply, Func.argVals, hf, bindArgs, Expr.evalList,
    Expr.eval, idx_orderCust, Interp.addTuple] at hsat
  have := cust_unique hsat (o := "o1") (c := "alice") (c' := "bob") (by simp) (by simp)
  simp at this

/-! ## Printed forms -/

/--
info: REASSIGN(o,d,c)
 KILL ^ordersByCust(d,o)
 SET ^orders(o,"cust")=c
 SET ^ordersByCust(c,o)="*"
 QUIT
-/
#guard_msgs in
#eval match Print.func reassign with | .ok s => IO.println s | .error e => IO.println e

/--
info: SPEC REASSIGN(o:str+,d:str+,c:str+) FOR Orders
 CASE moved
  REQUIRES OrderCust(o,d)
  REMOVES OrderCust(o,d)
  ADDS OrderCust(o,c)
  ENSURES ^orders(o,"cust")=c
-/
#guard_msgs in
#eval IO.println (Print.spec reassign "Orders" reassignSpec)

/--
info: 'Examples.OrderIndex.reassign_meets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms reassign_meets

/--
info: 'Examples.OrderIndex.forgetful_unmeetable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms forgetful_unmeetable

end Examples.OrderIndex
