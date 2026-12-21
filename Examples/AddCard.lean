import Examples.ECommerce
import SchemaTypes.MUMPS.Print

/-!
# Specifying and verifying `ADDCARD`

The function `ADDCARD(c,k,a,t)` (`addCard`, below) adds the card `k`, with billing address `a`
and card type `t`, to the customer `c`, provided the customer exists, the card does not, and the
card type is known. Both the function and its specification (`addCardSpec`) are written in MUMPS
notation, with the commands `mumps_func` and `mumps_spec`.

The parameters `c`, `k` and `t` are used as subscripts, so they have the sort `str+` of nonempty
strings: a call with an empty one has no guarantee. If the card is already there (case `present`),
the call keeps the database conforming without changing the predicates. If it is not, and the
customer and the card type exist (case `added`), the call adds the card, and the database conforms
once `CardId` includes `(c, k)`.

The specification speaks only of predicates; the function tests the database. They agree because
`ECommerce` is observable (`ECommerce.observable`): `CustId(c)` holds exactly when
`$DATA(^customers(c))`, `CardId(c,k)` exactly when `$DATA(^customers(c,"card",k))`, and
`CardType(t)` exactly when `$DATA(^cardTypes(t))` (`custId_iff`, `cardId_iff`, `cardType_iff`).

The components of a tuple in a predicate are keys of the database, so they are not empty:
`CardId(c,k)` implies `c'=""` and `k'=""` (`Schema.observe_nonempty`). So the sorts of `c` and `t`
follow from the conditions of the cases. The sort of `k` does not, since `'CardId(c,k)` says
nothing about `k`, and `not_added_untypedKey` shows that the case `added` is false without it.

`addCard_meets` proves both cases.

The proofs reason about the normal form of the schema, `ECommerce.normalForm`, a first-order tree
of dictionaries, records and refinements. `Schema.conforms_iff` says that a database conforms to
`ECommerce` exactly when it belongs to the normal form, and `simp` unfolds membership in the normal
form one node at a time.
-/

namespace Examples.AddCard

open SchemaTypes SchemaTypes.Surface SchemaTypes.MUMPS SchemaTypes.MUMPS.Spec

/-- Add the card `k`, with billing address `a` and card type `t`, to the customer `c`. -/
mumps_func addCard := r#"
ADDCARD(c,k,a,t)
 IF $DATA(^customers(c)),'$DATA(^customers(c,"card",k)),$DATA(^cardTypes(t)) SET ^customers(c,"card",k,"billingAddr")=a SET ^customers(c,"card",k,"cardType")=t
 QUIT
"#

/-- The specification of `ADDCARD`. -/
mumps_spec addCardSpec for addCard := r#"
SPEC ADDCARD(c:str+,k:str+,a,t:str+) FOR ECommerce
 CASE present
  REQUIRES CardId(c,k)
  PRESERVES CardId
 CASE added
  REQUIRES CustId(c),'CardId(c,k),CardType(t)
  ADDS CardId(c,k)
  ENSURES ^customers(c,"card",k,"billingAddr")=a,^customers(c,"card",k,"cardType")=t
"#

-- The command defined the cases `addCardSpec.present` and `addCardSpec.added`.
open addCardSpec

/-- The empty database conforms to the schema when every predicate is empty, so the hypotheses of
a case can be met. -/
theorem empty_conforms :
    ECommerce.Conforms (List.replicate 5 fun _ => False) Instance.empty := by
  rw [ECommerce.conforms_iff ECommerce.normalize_eq (by simp [Interp.Sat, ECommerce])]
  simp [ECommerce.normalForm, Interp.get]

/-! ## Reading the predicates off the database -/

/-- The numbers of the predicates, in declaration order (`Atom.glob`). -/
theorem idx_custId : ECommerce.predIdx "CustId" = some 1 := by decide
theorem idx_cardType : ECommerce.predIdx "CardType" = some 3 := by decide
theorem idx_cardId : ECommerce.predIdx "CardId" = some 4 := by decide

/-- The locations of the predicates that `ECommerce.observable` found. -/
theorem loc_custId : ECommerce.locate 1 = [.field "customers", .comp 0] := by decide
theorem loc_cardType : ECommerce.locate 3 = [.field "cardTypes", .comp 0] := by decide
theorem loc_cardId :
    ECommerce.locate 4 = [.field "customers", .comp 0, .field "card", .comp 1] := by decide

section Observe

variable {ρ : Interp} {glo : Instance} (hρ : ρ.Sat ECommerce.preds)
  (hI : ECommerce.Conforms ρ glo)

include hρ hI

theorem custId_iff (c : String) : ρ.get 1 [c] ↔ glo.Active ["customers", c] := by
  simpa [loc_custId, Obs.Seg.inst] using
    ECommerce.observe ECommerce.observable hρ hI (i := 1) rfl (ts := [c]) (by simp [PredSig.Dom, PredSig.sorts])

theorem cardType_iff (t : String) : ρ.get 3 [t] ↔ glo.Active ["cardTypes", t] := by
  simpa [loc_cardType, Obs.Seg.inst] using
    ECommerce.observe ECommerce.observable hρ hI (i := 3) rfl (ts := [t]) (by simp [PredSig.Dom, PredSig.sorts])

theorem cardId_iff (c k : String) :
    ρ.get 4 [c, k] ↔ glo.Active ["customers", c, "card", k] := by
  simpa [loc_cardId, Obs.Seg.inst] using
    ECommerce.observe ECommerce.observable hρ hI (i := 4) rfl (ts := [c, k]) (by simp [PredSig.Dom, PredSig.sorts])

end Observe

/-! ## The specification -/

/-- The arguments of sort `str+` are not empty. -/
theorem args_nonempty {c k a t : String} (h : ArgsAdmitted addCard addCardSpec.sorts [c, k, a, t]) :
    c ≠ "" ∧ k ≠ "" ∧ t ≠ "" := by
  refine ⟨(StrSort.admits_strPlus _).mp (h "c" .strPlus (by simp [addCardSpec]) c ?_),
    (StrSort.admits_strPlus _).mp (h "k" .strPlus (by simp [addCardSpec]) k ?_),
    (StrSort.admits_strPlus _).mp (h "t" .strPlus (by simp [addCardSpec]) t ?_)⟩ <;>
  simp [Func.argVals, addCard, bindArgs]

/-- The case in which the card is already there: nothing changes. -/
theorem present_holds : present.Holds ECommerce addCard addCardSpec.sorts := by
  intro args ρ glo L hlen hsorts hρ hI hreq
  match args, hlen with
  | [c, k, a, t], _ =>
  simp [present, Cond.Holds, Func.argVals, addCard, bindArgs, Expr.evalList,
    Expr.eval, idx_cardId] at hreq
  -- The card is in the database.
  obtain ⟨hc0, hk0, -⟩ := args_nonempty hsorts
  have hcard := (cardId_iff hρ hI c k).mp hreq
  have hcu : glo.Active ["customers", c] := by
    simp only [Instance.active_cons, Instance.active_nil] at hcard ⊢
    exact Instance.Nonempty.of_sub (Instance.Nonempty.of_sub hcard)
  -- So the routine does nothing.
  simp [Case.apply, present, Effect.apply, Func.call, addCard, exec, evalConds, Cond.eval,
    GRef.path, evalSubs, Expr.eval, bindArgs, hc0, hk0, hcu, hcard]
  exact ⟨hρ, hI⟩

/-- The case in which the card is added. -/
theorem added_holds : added.Holds ECommerce addCard addCardSpec.sorts := by
  intro args ρ glo L hlen hsorts hρ hI hreq
  match args, hlen with
  | [c, k, a, t], _ =>
  simp [added, Cond.Holds, Func.argVals, addCard, bindArgs, Expr.evalList,
    Expr.eval, idx_cardId, idx_cardType, idx_custId] at hreq
  obtain ⟨hcust, hnck, htype⟩ := hreq
  obtain ⟨hc0, hk0, ht0⟩ := args_nonempty hsorts
  -- Read the predicates off the database.
  have h1 := (custId_iff hρ hI c).mp hcust
  have h2 : ¬ glo.Active ["customers", c, "card", k] := fun h =>
    hnck ((cardId_iff hρ hI c k).mpr h)
  have h3 := (cardType_iff hρ hI t).mp htype
  -- Name the five relations.
  have hρ₀ := hρ
  simp only [Interp.Sat, ECommerce, Forall₂.right_cons_iff, Forall₂.right_nil_iff] at hρ₀
  obtain ⟨R0, _, rfl, -, R1, _, rfl, -, R2, _, rfl, -, R3, _, rfl, -, R4, _, rfl, -, rfl⟩ := hρ₀
  have hI' := (ECommerce.conforms_iff ECommerce.normalize_eq hρ glo).mp hI
  simp [ECommerce.normalForm] at hI'
  obtain ⟨hroot, hkeys, hitems, hct, ⟨hcu0, hcuKeys, hcuAll⟩, hpids, hanon⟩ := hI'
  simp only [Instance.active_cons, Instance.active_nil] at h1 h2 h3
  simp [Case.apply, added, Func.call, Func.argVals, addCard, exec, evalConds, Cond.eval, GRef.path,
    evalSubs, Expr.eval, Expr.evalList, bindArgs, Effect.apply, idx_cardId, Cond.Holds, Term.val,
    hc0, hk0, ht0, h1, h2, h3, Interp.addTuple]
  -- `(c, k)` satisfies the requirement of `CardId`, because `c` is a customer
  have hsat : Interp.Sat [R0, R1, R2, R3, fun us => R4 us ∨ us = [c, k]] ECommerce.preds := by
    have h := hρ
    simp [Interp.Sat, ECommerce, PredSig.sorts] at h ⊢
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    rintro ts (hts | rfl)
    · exact h.2.2.2.2 ts hts
    · simpa using hcust
  refine ⟨hsat, ?_⟩
  · -- Only the customer `c` changes; the other top-level dictionaries do not.
    rw [ECommerce.conforms_iff ECommerce.normalize_eq hsat]
    simp [ECommerce.normalForm]
    refine ⟨hroot, ?_, hitems, hct, ⟨hcu0, ?_, ?_⟩, hpids, hanon⟩
    · intro u hu
      by_cases hu' : u = "customers"
      · simp [hu']
      · simp [hu'] at hu; exact hkeys u hu
    · intro u hu
      by_cases hu' : u = c
      · exact hu' ▸ ⟨hc0, hcust⟩
      · simp [hu'] at hu; exact hcuKeys u hu
    · -- every customer's record
      intro u hu3
      by_cases hu' : u = c
      · subst hu'
        obtain ⟨hc0', hckeys, hname, ⟨hp0, hpk, hpall⟩, hcard0, hcardKeys, hcardAll⟩ :=
          hcuAll u hu3
        have hCk := Instance.eq_empty_of_not_nonempty h2
        simp
        refine ⟨hc0', ?_, hname, ⟨hp0, hpk, ?_⟩, hcard0, ?_, ?_⟩
        · -- the keys of the customer are still `name`, `purchases` and `card`
          intro w hw
          by_cases hw' : w = "card"
          · simp [hw']
          · simp [hw'] at hw; exact hckeys w hw
        · -- each purchase still refers to a card of the customer
          intro p hp hpne
          obtain ⟨h₁, h₂, h₃, s₁, h₄, h₅⟩ := hpall p hp hpne
          exact ⟨h₁, h₂, h₃, s₁, h₄, .inl h₅⟩
        · -- every card is in `CardId`, including the new one, and its key is not empty
          intro w hw
          by_cases hw' : w = k
          · subst hw'; exact ⟨hk0, .inr rfl⟩
          · simp [hw'] at hw
            obtain ⟨hne, hw₀⟩ := hcardKeys w hw
            exact ⟨hne, .inl hw₀⟩
        · intro w hw
          by_cases hw' : w = k
          · -- the new card
            subst hw'
            have hroot' : glo ["customers", u, "card", w] = none := by
              simpa using congrFun hCk []
            simp [hCk]
            refine ⟨hroot', ?_, ⟨a, rfl⟩, ⟨t, rfl, htype⟩⟩
            intro f hf
            by_cases hf₁ : f = "cardType"
            · exact .inr hf₁
            by_cases hf₂ : f = "billingAddr"
            · exact .inl hf₂
            simp [hf₁, hf₂] at hf
          · -- the other cards are unchanged
            have hw₀ : R4 [u, w] := hw.resolve_right hw'
            simpa [hw'] using hcardAll w hw₀
      · -- the other customers are unchanged, and `CardId` is unchanged for them
        simpa [hu'] using hcuAll u hu3

theorem addCard_meets : addCard.Meets ECommerce addCardSpec := by
  intro c hc
  simp only [addCardSpec, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact present_holds
  · exact added_holds

/-! ## A wrong specification

`'CardId(c,k)` does not imply `k'=""`, and `ADDCARD` fails on an empty `k`: the subscript of
`$DATA(^customers(c,"card",k))` is empty, which is an error in MUMPS. So the case `added` is false
if `k` is any string rather than a nonempty one. -/

theorem not_added_untypedKey :
    ¬ added.Holds ECommerce addCard [("c", .strPlus), ("t", .strPlus)] := by
  intro h
  -- One customer `c` named `n`, one card type `t`, and no cards.
  let ρ : Interp := [fun _ => False, (· = ["c"]), fun _ => False, (· = ["t"]), fun _ => False]
  let glo : Instance :=
    (Instance.empty.set ["cardTypes", "t"] "*").set ["customers", "c", "name"] "n"
  have hρ : ρ.Sat ECommerce.preds := by
    simp [ρ, Interp.Sat, ECommerce, PredSig.sorts]
  have hI : ECommerce.Conforms ρ glo := by
    rw [ECommerce.conforms_iff ECommerce.normalize_eq hρ]
    simp [ρ, glo, ECommerce.normalForm]
    refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, ⟨"n", rfl⟩⟩
    · by_cases h₁ : u = "cardTypes"
      · simp [h₁]
      by_cases h₂ : u = "customers"
      · simp [h₂]
      simp [h₁, h₂] at hu
    · by_cases h : u = "t"
      · simp [h]
      · simp [h] at hu
    · by_cases h : u = "c"
      · simp [h]
      · simp [h] at hu
    · by_cases h : u = "name"
      · simp [h]
      · simp [h] at hu
  have hsorts : ArgsAdmitted addCard [("c", .strPlus), ("t", .strPlus)] ["c", "", "a", "t"] := by
    simp only [ArgsAdmitted, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    rintro x c (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) v hv <;> simp [Func.argVals, addCard, bindArgs] at hv <;>
      simp [← hv]
  have hreq : ∀ φ ∈ added.requires,
      φ.Holds ECommerce (addCard.argVals ["c", "", "a", "t"]) ρ glo := by
    simp [added, Cond.Holds, Func.argVals, addCard, bindArgs,
      Expr.evalList, Expr.eval, idx_cardId, idx_cardType, idx_custId, ρ]
  obtain ⟨s', hcall, -⟩ := h ["c", "", "a", "t"] ρ glo (fun _ => none) rfl hsorts hρ hI hreq
  simp [Func.call, addCard, exec, evalConds, Cond.eval, GRef.path, evalSubs, Expr.eval, bindArgs,
    glo] at hcall

/-! ## Checks and printed forms -/

-- The specification is well formed: its variables are parameters and its predicates exist.
-- `mumps_spec` proved this.
/-- info: Examples.AddCard.addCardSpec.wellFormed : (check ECommerce addCard addCardSpec).isOk = true -/
#guard_msgs in
#check addCardSpec.wellFormed

/-- The message of `Spec.check`, or `ok`. -/
def checkMsg (cases : List Case) (sorts : List (String × StrSort) := addCardSpec.sorts) : String :=
  match Spec.check ECommerce addCard { sorts, cases } with
  | .ok () => "ok"
  | .error e => e

-- `PRESERVES` must not contradict an `ADDS` of the same case.
/-- info: "in case added: the case both preserves CardId and adds to or removes from it" -/
#guard_msgs in
#eval checkMsg [{ added with effects := added.effects ++ [.preserves "CardId"] }]

-- A misspelled predicate is rejected, rather than making the case hold vacuously.
/-- info: "in case present: CardID is not a predicate of the schema" -/
#guard_msgs in
#eval checkMsg [{ present with effects := [.preserves "CardID"] }]

-- Only parameters have sorts.
/-- info: "x is not a parameter of ADDCARD" -/
#guard_msgs in
#eval checkMsg [present] [("x", .strPlus)]

/--
info: ADDCARD(c,k,a,t)
 IF $DATA(^customers(c)),'$DATA(^customers(c,"card",k)),$DATA(^cardTypes(t)) SET ^customers(c,"card",k,"billingAddr")=a SET ^customers(c,"card",k,"cardType")=t
 QUIT
-/
#guard_msgs in
#eval match Print.func addCard with | .ok s => IO.println s | .error e => IO.println e

/--
info: SPEC ADDCARD(c:str+,k:str+,a,t:str+) FOR ECommerce
 CASE present
  REQUIRES CardId(c,k)
  PRESERVES CardId
 CASE added
  REQUIRES CustId(c),'CardId(c,k),CardType(t)
  ADDS CardId(c,k)
  ENSURES ^customers(c,"card",k,"billingAddr")=a,^customers(c,"card",k,"cardType")=t
-/
#guard_msgs in
#eval IO.println (Print.spec addCard "ECommerce" addCardSpec)

/--
info: 'Examples.AddCard.addCard_meets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms addCard_meets

end Examples.AddCard
