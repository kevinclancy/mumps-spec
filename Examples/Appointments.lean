import SchemaTypes

/-!
# Clinic appointments: every feature at once

A clinic keeps its appointments in two globals.

* `^appts(s,"party")` stores the party that booked the slot `s`.
* `^byParty(p,s)` is a secondary index of the same bookings by party.

The schema `Clinic` uses every feature of the schema language:

* **Tuple sorts.** A slot is a packed key `clinic^yyyy-mm-dd^time`. It is a tuple whose second
  field is itself a tuple (`Day`), and `without` keeps the delimiters out of the fields.
* **Union sorts.** A party is a patient `P:id`, a member of staff `S:id`, or the literal
  `walkin`. The alternatives are told apart by their prefixes.
* **A secondary index.** `^byParty` holds exactly the bookings (the total reading of its guards),
  so `Booked` is observable there.
* **A functional dependency.** `where s -> p`: a slot is booked by at most one party.

Two MUMPS functions change the database.

* `BOOK(c,d,t,p)` packs the slot `c_"^"_d_"^"_t` itself, and books it for the patient `p` if it is
  free. Its specification gives the parameters the sorts `Code`, `Day`, `Num` and `Patient`. The
  proof `book_meets` uses the tuple sort to show that the packed string is a slot (`slot_admits`),
  and subsorting to show that a patient is a party.
* `CANCEL(s,p)` kills the appointment and its index entry. The proof `cancel_meets` uses the
  dependency: `p` is the only party that booked `s`, so no other booking of `s` is left without its
  appointment, and no other index entry points at `s`.

Reading the database:

* `index_sound`: by the dependency, an index entry `^byParty(p,s)` means that `p` booked `s`.
* `appt_pieces`: by the tuple sort, the key of an appointment splits at `^` into a clinic code,
  a day and a time.
* `party_cases`: by the union sort, a party in the index is a patient, a member of staff, or
  `walkin`.
-/

namespace Examples.Appointments

open SchemaTypes SchemaTypes.Surface SchemaTypes.Surface.DSL SchemaTypes.MUMPS SchemaTypes.MUMPS.Spec

/-- Appointments, and a secondary index of them by party. -/
schema Clinic :=
  sort Num = (str+ without '^', ':', '-')
  sort Code = (str+ without '^', ':')
  sort Day = tuple '-' { y : Num, m : Num, d : Num }
  sort Slot = tuple '^' { clinic : Code, day : Day, time : Num }
  sort Patient = tuple ':' { kind : "P", id : Code }
  sort Staff = tuple ':' { kind : "S", id : Code }
  sort Party = | Patient | Staff | "walkin"
  predicates
    Appt(s : Slot)
    Booked(s : Slot, p : Party | Appt(s)) where s -> p
  end
  { appts : { [s : Slot] Appt(s) : { party : { p : Party | Booked(s, p) } } },
    byParty : { [p : Party, s : Slot] Appt(s), Booked(s, p) : "*" } }

/-! ## The schema -/

/--
info: predicates Appt(s : tuple '^' { clinic : (str+ without '^', ':'), day : tuple '-' { y : (str+ without '^', ':', '-'), m : (str+ without '^', ':', '-'), d : (str+ without '^', ':', '-') }, time : (str+ without '^', ':', '-') }) Booked(s : tuple '^' { clinic : (str+ without '^', ':'), day : tuple '-' { y : (str+ without '^', ':', '-'), m : (str+ without '^', ':', '-'), d : (str+ without '^', ':', '-') }, time : (str+ without '^', ':', '-') }, p : (tuple ':' { kind : "P", id : (str+ without '^', ':') } | tuple ':' { kind : "S", id : (str+ without '^', ':') } | "walkin") | Appt(s)) where s -> p end { appts : { [s : tuple '^' { clinic : (str+ without '^', ':'), day : tuple '-' { y : (str+ without '^', ':', '-'), m : (str+ without '^', ':', '-'), d : (str+ without '^', ':', '-') }, time : (str+ without '^', ':', '-') }] Appt(s) : { party : { p : (tuple ':' { kind : "P", id : (str+ without '^', ':') } | tuple ':' { kind : "S", id : (str+ without '^', ':') } | "walkin") | Booked(s, p) } } }, byParty : { [p : (tuple ':' { kind : "P", id : (str+ without '^', ':') } | tuple ':' { kind : "S", id : (str+ without '^', ':') } | "walkin"), s : tuple '^' { clinic : (str+ without '^', ':'), day : tuple '-' { y : (str+ without '^', ':', '-'), m : (str+ without '^', ':', '-'), d : (str+ without '^', ':', '-') }, time : (str+ without '^', ':', '-') }] Appt(s), Booked(s, p) : "*" } }
-/
#guard_msgs in
#eval IO.println (toString Clinic)

-- `Appt` is read off the appointments, and `Booked` off the index.
/--
info: Appt at ^appts(s)
Booked at ^byParty(p,s)
-/
#guard_msgs in
#eval (List.range 2).forM fun i => IO.println (Clinic.showLocation i)

/-- The named sorts, for printing specifications. -/
def sortNames : List (String × StrSort) :=
  [("Num", Clinic.Num), ("Code", Clinic.Code), ("Day", Clinic.Day), ("Slot", Clinic.Slot),
    ("Patient", Clinic.Patient), ("Staff", Clinic.Staff), ("Party", Clinic.Party)]

theorem idx_appt : Clinic.predIdx "Appt" = some 0 := by decide
theorem idx_booked : Clinic.predIdx "Booked" = some 1 := by decide

/-! ## The sorts -/

/-- **Packing a slot.** A clinic code, a day and a time joined by `^` form a slot, because no
field before a `^` can contain one. -/
theorem slot_admits {c d t : String} (hc : Clinic.Code.Admits c) (hd : Clinic.Day.Admits d)
    (ht : Clinic.Num.Admits t) : Clinic.Slot.Admits (c ++ "^" ++ d ++ "^" ++ t) := by
  unfold StrSort.Admits at *
  exact .tuple hc (.tuple hd (.field ht) rfl) (by simp)

/-- A string of a sort that admits only nonempty strings is not empty, so it can be a subscript. -/
theorem ne_of_admits {c : StrSort} {s : String} (h : c.Admits s) (hc : c.nonempty = true) :
    s ≠ "" :=
  fun e => h.nonempty hc (String.toList_eq_nil_iff.mpr e)

/-- **The pieces of a slot.** A slot splits at its first `^` into a clinic code (what
`$PIECE(s,"^",1)` computes) and the rest, and the rest splits at its first `^` into a day and a
time. -/
theorem slot_pieces {l : List Char} (h : Clinic.Slot.Matches l) :
    Clinic.Code.Matches (l.takeWhile (· != '^')) ∧
      Clinic.Day.Matches ((l.dropWhile (· != '^')).tail.takeWhile (· != '^')) ∧
      Clinic.Num.Matches ((l.dropWhile (· != '^')).tail.dropWhile (· != '^')).tail := by
  have hw : (StrSort.tuple "clinic" Clinic.Code
      [('^', false, "day", Clinic.Day), ('^', false, "time", Clinic.Num)]).Wf := Clinic.Slot.wf
  obtain ⟨h₁, h₂⟩ := hw.tuple_piece h
  have hw' : (StrSort.tuple "day" Clinic.Day [('^', false, "time", Clinic.Num)]).Wf := by
    cases hw; assumption
  obtain ⟨h₃, h₄⟩ := hw'.tuple_piece h₂
  exact ⟨h₁, h₃, StrSort.matches_tuple_nil.mp h₄⟩

/-- **The kinds of party.** A party is a patient, a member of staff, or `walkin`, and the union is
discriminated by prefixes, so it is exactly one of them. -/
theorem party_cases {p : String} (h : Clinic.Party.Admits p) :
    Clinic.Patient.Admits p ∨ Clinic.Staff.Admits p ∨ p = "walkin" := by
  unfold StrSort.Admits at h
  rw [Clinic.Party.eq_1] at h
  cases h with
  | union hm hp =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr ((StrSort.admits_lit _ _).mp hp))

/-- No string is both a patient and a member of staff. -/
theorem patient_not_staff {p : String} (h₁ : Clinic.Patient.Admits p)
    (h₂ : Clinic.Staff.Admits p) : False := by
  have hw : (StrSort.union [Clinic.Patient, Clinic.Staff, .lit "walkin"]).Wf := Clinic.Party.wf
  have hd := hw.union_disjoint
  rw [List.pairwise_cons] at hd
  exact hd.1 Clinic.Staff (by simp) _ h₁ h₂

/-! ## The predicates and the database

`sat_iff` and `clinic_conforms_iff` restate what it means for relations to interpret the
predicates, and for a database to conform, with the sorts named. Every later proof starts from
them. -/

/-- Relations `A` and `B` interpret `Appt` and `Booked`: their tuples have the sorts of the
formals, a booked slot is an appointment, and the dependency `s -> p` holds. -/
theorem sat_iff {A B : List String → Prop} : Interp.Sat [A, B] Clinic.preds ↔
    (∀ ts, A ts → ∃ s, ts = [s] ∧ Clinic.Slot.Admits s) ∧
    (∀ ts, B ts → ∃ s p, ts = [s, p] ∧ Clinic.Slot.Admits s ∧ Clinic.Party.Admits p ∧ A [s]) ∧
    (∀ s p q, B [s, p] → B [s, q] → p = q) := by
  simp [Interp.Sat, Clinic, PredSig.sorts, PredSig.Functional, FunDep.Holds, PredSig.Dom,
    Forall₂.right_cons_iff, Forall₂.right_nil_iff]
  rw [← Clinic.Slot.eq_1, ← Clinic.Party.eq_1]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h0, _, hB, h1, h2⟩
    obtain rfl : B = _ := by simpa using hB
    have h1' : ∀ ts, B ts → ∃ s p, ts = [s, p] ∧ Clinic.Slot.Admits s ∧ Clinic.Party.Admits p ∧
        A [s] := by
      intro ts hts
      obtain ⟨⟨a, _, rfl, ha, b, rfl, hb⟩, hA⟩ := h1 ts hts
      exact ⟨a, b, rfl, ha, hb, by simpa using hA⟩
    refine ⟨h0, h1', fun s p q hp hq => ?_⟩
    obtain ⟨_, _, he, hs, hpa, -⟩ := h1' _ hp
    obtain ⟨_, _, he', -, hqa, -⟩ := h1' _ hq
    simp only [List.cons.injEq, and_true] at he he'
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨-, rfl⟩ := he'
    simpa using h2 _ _ _ _ rfl hs _ rfl hpa _ _ rfl hs _ rfl hqa hp hq rfl
  · rintro ⟨h0, h1, h2⟩
    refine ⟨A, [B], ⟨rfl, rfl⟩, h0, B, rfl, fun ts hts => ?_, ?_⟩
    · obtain ⟨s, p, rfl, hs, hp, hA⟩ := h1 ts hts
      exact ⟨⟨s, [p], rfl, hs, p, rfl, hp⟩, by simpa using hA⟩
    · rintro _ _ x _ rfl - y rfl - _ _ rfl - z rfl - hts hus h0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      subst h0
      simpa using h2 _ _ _ hts hus

/-- A database conforms to `Clinic`, under relations `A` and `B` that interpret its predicates. -/
theorem clinic_conforms_iff {A B : List String → Prop} (hρ : Interp.Sat [A, B] Clinic.preds)
    (glo : Instance) : Clinic.Conforms [A, B] glo ↔
      glo [] = none ∧
      (∀ t, (glo.sub t).Nonempty → t = "appts" ∨ t = "byParty") ∧
      (glo ["appts"] = none ∧
        (∀ s, ((glo.sub "appts").sub s).Nonempty → s ≠ "" ∧ Clinic.Slot.Admits s ∧ A [s]) ∧
        ∀ s, Clinic.Slot.Admits s → A [s] →
          glo ["appts", s] = none ∧
          (∀ f, (((glo.sub "appts").sub s).sub f).Nonempty → f = "party") ∧
          ∃ p, ((glo.sub "appts").sub s).sub "party" = .leaf p ∧ Clinic.Party.Admits p ∧
            B [s, p]) ∧
      glo ["byParty"] = none ∧
      (∀ p, ((glo.sub "byParty").sub p).Nonempty → p ≠ "" ∧ Clinic.Party.Admits p) ∧
      ∀ p, Clinic.Party.Admits p →
        glo ["byParty", p] = none ∧
        (∀ s, (((glo.sub "byParty").sub p).sub s).Nonempty →
          s ≠ "" ∧ Clinic.Slot.Admits s ∧ A [s] ∧ B [s, p]) ∧
        ∀ s, Clinic.Slot.Admits s → A [s] → B [s, p] →
          ((glo.sub "byParty").sub p).sub s = .leaf "*" := by
  rw [Clinic.conforms_iff Clinic.normalize_eq hρ]
  simp [Clinic.normalForm]
  rw [← Clinic.Slot.eq_1, ← Clinic.Party.eq_1]
  intros
  exact Iff.rfl

/-! ## Reading the database -/

section Read

variable {R0 R1 : List String → Prop} {glo : Instance} (hρ : Interp.Sat [R0, R1] Clinic.preds)
  (hI : Clinic.Conforms [R0, R1] glo)
include hρ hI

/-- **Reading the index.** If the index lists the slot `s` under the party `p`, then `p` is the
party stored with the appointment. This needs the dependency: without it, `Booked` could relate
`s` to two parties, one stored in the appointment and both in the index. -/
theorem index_sound {p s : String} (h : glo.Active ["byParty", p, s]) :
    glo ["appts", s, "party"] = some p := by
  obtain ⟨-, -, ⟨-, -, haAll⟩, -, hbKeys, hbAll⟩ := (clinic_conforms_iff hρ glo).mp hI
  simp only [Instance.active_cons, Instance.active_nil] at h
  obtain ⟨-, hp⟩ := hbKeys p (Instance.Nonempty.of_sub h)
  obtain ⟨-, hs, hA, hB⟩ := (hbAll p hp).2.1 s h
  obtain ⟨-, -, q, hq, -, hB'⟩ := haAll s hs hA
  obtain rfl := (sat_iff.mp hρ).2.2 _ _ _ hB hB'
  simpa using congrFun hq []

/-- **The pieces of an appointment's key.** The key of every appointment is a slot, so it splits
into a clinic code, a day and a time. -/
theorem appt_pieces {s : String} (h : glo.Active ["appts", s]) :
    Clinic.Code.Matches (s.toList.takeWhile (· != '^')) ∧
      Clinic.Day.Matches ((s.toList.dropWhile (· != '^')).tail.takeWhile (· != '^')) ∧
      Clinic.Num.Matches ((s.toList.dropWhile (· != '^')).tail.dropWhile (· != '^')).tail := by
  obtain ⟨-, -, ⟨-, haKeys, -⟩, -⟩ := (clinic_conforms_iff hρ glo).mp hI
  simp only [Instance.active_cons, Instance.active_nil] at h
  exact slot_pieces (haKeys s h).2.1

/-- **The parties in the index.** Each is a patient, a member of staff, or `walkin`. -/
theorem index_parties {p : String} (h : glo.Active ["byParty", p]) :
    Clinic.Patient.Admits p ∨ Clinic.Staff.Admits p ∨ p = "walkin" := by
  obtain ⟨-, -, -, -, hbKeys, -⟩ := (clinic_conforms_iff hρ glo).mp hI
  simp only [Instance.active_cons, Instance.active_nil] at h
  exact party_cases (hbKeys p h).2

end Read

/-! ## Booking a slot

`BOOK` builds the slot from its pieces with the concatenation operator `_`. It keeps the slot in the local
variable `s`, and `NEW s` saves the value that `s` may have in the caller (`book_locals`). -/

/-- Book the slot of the clinic `c` on the day `d` at the time `t` for the party `p`, if it is
free. -/
mumps_func book := r#"
BOOK(c,d,t,p)
 NEW s
 SET s=c_"^"_d_"^"_t
 IF '$DATA(^appts(s)) SET ^appts(s,"party")=p SET ^byParty(p,s)="*"
 QUIT
"#

/-- The specification of `BOOK`. Only patients book through it. -/
mumps_spec bookSpec for book := r#"
SPEC BOOK(c:Code,d:Day,t:Num,p:Patient) FOR Clinic
 CASE booked
  REQUIRES 'Appt(c_"^"_d_"^"_t)
  ADDS Appt(c_"^"_d_"^"_t),Booked(c_"^"_d_"^"_t,p)
  ENSURES ^appts(c_"^"_d_"^"_t,"party")=p
 CASE taken
  REQUIRES Appt(c_"^"_d_"^"_t)
  PRESERVES Appt,Booked
"#

open bookSpec

/-- The arguments form a slot, and `p` is a party: a patient is one (`Patient ≤ Party`). -/
theorem book_args {c d t p : String} (h : ArgsAdmitted book bookSpec.sorts [c, d, t, p]) :
    Clinic.Slot.Admits (c ++ "^" ++ d ++ "^" ++ t) ∧ Clinic.Party.Admits p := by
  have arg : ∀ x k v, (x, k) ∈ bookSpec.sorts → book.argVals [c, d, t, p] x = some v → k.Admits v :=
    fun x k v hm hv => h x k hm v hv
  refine ⟨slot_admits (arg "c" _ _ (by simp [bookSpec]) (by simp [Func.argVals, book, bindArgs]))
    (arg "d" _ _ (by simp [bookSpec]) (by simp [Func.argVals, book, bindArgs]))
    (arg "t" _ _ (by simp [bookSpec]) (by simp [Func.argVals, book, bindArgs])), ?_⟩
  exact StrSort.Le.admits (show Clinic.Patient ≤ Clinic.Party by decide)
    (arg "p" _ _ (by simp [bookSpec]) (by simp [Func.argVals, book, bindArgs]))

/-- The case in which the slot is free. -/
theorem booked_holds : booked.Holds Clinic book bookSpec.sorts := by
  intro args ρ glo L hlen hsorts hρ hI hreq
  match args, hlen with
  | [c, d, t, p], _ =>
  obtain ⟨hs, hp⟩ := book_args hsorts
  simp [booked, Cond.Holds, Func.argVals, book, bindArgs, Expr.evalList, Expr.eval,
    idx_appt] at hreq
  have hρ₀ := hρ
  simp only [Interp.Sat, Clinic, Forall₂.right_cons_iff, Forall₂.right_nil_iff] at hρ₀
  obtain ⟨R0, _, rfl, -, R1, _, rfl, -, rfl⟩ := hρ₀
  have hI' := (clinic_conforms_iff hρ glo).mp hI
  obtain ⟨hroot, hkeys, ⟨ha0, haKeys, haAll⟩, hb0, hbKeys, hbAll⟩ := hI'
  simp only [Interp.get_cons_zero] at hreq
  have hs0 := ne_of_admits hs (by decide)
  have hp0 := ne_of_admits hp (by decide)
  -- the slot is free
  have hfree : ¬ glo.Active ["appts", c ++ "^" ++ d ++ "^" ++ t] := by
    simp only [Instance.active_cons, Instance.active_nil]
    exact fun h => hreq (haKeys _ h).2.2
  simp [Case.apply, booked, Func.call, Func.argVals, book, exec, evalConds, Cond.eval, GRef.path,
    evalSubs, Expr.eval, Expr.evalList, bindArgs, Effect.apply, idx_appt, idx_booked, Cond.Holds,
    Term.val, Interp.addTuple, hfree, hs0, hp0]
  generalize c ++ "^" ++ d ++ "^" ++ t = s at *
  have hsat : Interp.Sat [fun us => R0 us ∨ us = [s], fun us => R1 us ∨ us = [s, p]]
      Clinic.preds := by
    obtain ⟨h0, h1, h2⟩ := sat_iff.mp hρ
    -- no party had booked the slot, because `Booked` requires `Appt`
    have hnone : ∀ q, ¬ R1 [s, q] := fun q hq => by
      obtain ⟨_, _, he, -, -, hA⟩ := h1 _ hq
      simp only [List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hreq hA
    refine sat_iff.mpr ⟨?_, ?_, ?_⟩
    · rintro ts (hts | rfl)
      · exact h0 ts hts
      · exact ⟨s, rfl, hs⟩
    · rintro ts (hts | rfl)
      · obtain ⟨s', p', rfl, h₁, h₂, h₃⟩ := h1 ts hts
        exact ⟨s', p', rfl, h₁, h₂, .inl h₃⟩
      · exact ⟨s, p, rfl, hs, hp, .inr rfl⟩
    · -- the dependency `s -> p`: the only tuple with the slot `s` is the new one
      rintro s' q q' (hq | hq) (hq' | hq')
      · exact h2 _ _ _ hq hq'
      · simp only [List.cons.injEq, and_true] at hq'
        obtain ⟨rfl, rfl⟩ := hq'
        exact (hnone _ hq).elim
      · simp only [List.cons.injEq, and_true] at hq
        obtain ⟨rfl, rfl⟩ := hq
        exact (hnone _ hq').elim
      · simp only [List.cons.injEq, and_true] at hq hq'
        rw [hq.2, hq'.2]
  refine ⟨hsat, ?_⟩
  rw [clinic_conforms_iff hsat]
  simp
  have hB : ∀ {u q}, R1 [u, q] → R0 [u] := fun hq => by
    obtain ⟨_, _, he, -, -, hA⟩ := (sat_iff.mp hρ).2.1 _ hq
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hA
  refine ⟨hroot, ?_, ⟨ha0, ?_, ?_⟩, hb0, ?_, fun q hq => ⟨(hbAll q hq).1, ?_, ?_⟩⟩
  · -- the top-level keys
    intro u hu
    by_cases h₁ : u = "appts"
    · exact .inl h₁
    by_cases h₂ : u = "byParty"
    · exact .inr h₂
    simp [h₁, h₂] at hu
    exact hkeys u hu
  · -- the keys of `^appts`: the new one is a slot in `Appt`
    intro u hu
    by_cases h : u = s
    · subst h; exact ⟨hs0, hs, .inr rfl⟩
    simp [h] at hu
    obtain ⟨h₁, h₂, h₃⟩ := haKeys u hu
    exact ⟨h₁, h₂, .inl h₃⟩
  · -- each appointment stores its party; the new one stores `p`
    intro u hu hA
    by_cases h : u = s
    · subst h
      have hempty : (glo.sub "appts").sub u = Instance.empty :=
        Instance.eq_empty_of_not_nonempty (by simpa using hfree)
      refine ⟨by simpa using congrFun hempty [], fun f hf => ?_, p, by simp [hempty], hp,
        .inr ⟨rfl, rfl⟩⟩
      by_cases hf' : f = "party"
      · exact hf'
      simp [hempty, hf'] at hf
    · simp only [h, or_false] at hA
      obtain ⟨h₁, h₂, q, h₃, h₄, h₅⟩ := haAll u hu hA
      simp [h]
      exact ⟨h₁, h₂, q, h₃, h₄, h₅⟩
  · -- the keys of `^byParty`
    intro q hq
    by_cases h : q = p
    · subst h; exact ⟨hp0, hp⟩
    simp [h] at hq
    exact hbKeys q hq
  · -- each entry of the index is a booking
    intro u hu
    by_cases hn : q = p ∧ u = s
    · obtain ⟨rfl, rfl⟩ := hn
      exact ⟨hs0, hs, .inr rfl, .inr ⟨rfl, rfl⟩⟩
    have hu' : (((glo.sub "byParty").sub q).sub u).Nonempty := by
      by_cases h₁ : q = p
      · subst h₁
        have h₂ : u ≠ s := fun h => hn ⟨rfl, h⟩
        simpa [h₂] using hu
      · simpa [h₁] using hu
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (hbAll q hq).2.1 u hu'
    exact ⟨h₁, h₂, .inl h₃, .inl h₄⟩
  · -- each booking is an entry of the index
    intro u hu _ hBk
    by_cases hn : q = p ∧ u = s
    · obtain ⟨rfl, rfl⟩ := hn
      -- the entry was empty before the `SET`, because the slot was not booked
      have hempty : ((glo.sub "byParty").sub q).sub u = Instance.empty := by
        apply Instance.eq_empty_of_not_nonempty
        intro hne
        exact hreq ((hbAll q hq).2.1 u hne).2.2.1
      simp [hempty]
    rcases hBk with hBk | ⟨h₁, h₂⟩
    · have hA := hB hBk
      have hus : u ≠ s := fun h => hreq (h ▸ hA)
      have := (hbAll q hq).2.2 u hu hA hBk
      by_cases h₁ : q = p
      · subst h₁; simpa [hus] using this
      · simpa [h₁] using this
    · exact absurd ⟨h₂, h₁⟩ hn

/-- The case in which the slot is taken: nothing changes. -/
theorem taken_holds : taken.Holds Clinic book bookSpec.sorts := by
  intro args ρ glo L hlen hsorts hρ hI hreq
  match args, hlen with
  | [c, d, t, p], _ =>
  obtain ⟨hs, -⟩ := book_args hsorts
  simp [taken, Cond.Holds, Func.argVals, book, bindArgs, Expr.evalList, Expr.eval,
    idx_appt] at hreq
  have hρ₀ := hρ
  simp only [Interp.Sat, Clinic, Forall₂.right_cons_iff, Forall₂.right_nil_iff] at hρ₀
  obtain ⟨R0, _, rfl, -, R1, _, rfl, -, rfl⟩ := hρ₀
  simp only [Interp.get_cons_zero] at hreq
  -- the slot is booked, so it stores a party
  have hbusy : glo.Active ["appts", c ++ "^" ++ d ++ "^" ++ t] := by
    obtain ⟨q, hq, -⟩ := (((clinic_conforms_iff hρ glo).mp hI).2.2.1.2.2 _ hs hreq).2.2
    simp only [Instance.active_cons, Instance.active_nil]
    exact Instance.Nonempty.of_sub (t := "party") (by rw [hq]; simp)
  simp [Case.apply, taken, Effect.apply, Func.call, Func.argVals, book, exec, evalConds, Cond.eval,
    GRef.path, evalSubs, Expr.eval, bindArgs, hbusy, ne_of_admits hs (by decide)]
  exact ⟨hρ, hI⟩

theorem book_meets : book.Meets Clinic bookSpec := by
  intro c hc
  simp only [bookSpec, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact booked_holds
  · exact taken_holds

/-- `BOOK` does not change the local variables of its caller. Without `NEW s`, `book.leaks` would be
`["s"]`: the caller's `s` would be the slot after the call. -/
theorem book_locals {args : List String} {glo : Instance} {L : Locals} {s' : State}
    (h : book.call args glo L = .ok s') : s'.loc = L :=
  Func.call_loc (by decide) h

/-! ## Cancelling an appointment -/

/-- Cancel the appointment in the slot `s`, which the party `p` booked. -/
mumps_func cancel := r#"
CANCEL(s,p)
 KILL ^appts(s)
 KILL ^byParty(p,s)
 QUIT
"#

/-- The specification of `CANCEL`. -/
mumps_spec cancelSpec for cancel := r#"
SPEC CANCEL(s:Slot,p:Party) FOR Clinic
 CASE cancelled
  REQUIRES Booked(s,p)
  REMOVES Booked(s,p),Appt(s)
  ENSURES '$DATA(^appts(s)),'$DATA(^byParty(p,s))
"#

open cancelSpec

/-- The arguments are a slot and a party. -/
theorem cancel_args {s p : String} (h : ArgsAdmitted cancel cancelSpec.sorts [s, p]) :
    Clinic.Slot.Admits s ∧ Clinic.Party.Admits p :=
  ⟨h "s" _ (by simp [cancelSpec]) s (by simp [Func.argVals, cancel, bindArgs]),
   h "p" _ (by simp [cancelSpec]) p (by simp [Func.argVals, cancel, bindArgs])⟩

/-- The only case of `CANCEL`. -/
theorem cancelled_holds : cancelled.Holds Clinic cancel cancelSpec.sorts := by
  intro args ρ glo L hlen hsorts hρ hI hreq
  match args, hlen with
  | [s, p], _ =>
  obtain ⟨hs, hp⟩ := cancel_args hsorts
  simp [cancelled, Cond.Holds, Func.argVals, cancel, bindArgs, Expr.evalList, Expr.eval,
    idx_booked] at hreq
  have hρ₀ := hρ
  simp only [Interp.Sat, Clinic, Forall₂.right_cons_iff, Forall₂.right_nil_iff] at hρ₀
  obtain ⟨R0, _, rfl, -, R1, _, rfl, -, rfl⟩ := hρ₀
  simp only [Interp.get_cons_succ, Interp.get_cons_zero] at hreq
  obtain ⟨h0, h1, h2⟩ := sat_iff.mp hρ
  have hB : ∀ {u q}, R1 [u, q] → R0 [u] := fun hq => by
    obtain ⟨_, _, he, -, -, hA⟩ := h1 _ hq
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hA
  have hI' := (clinic_conforms_iff hρ glo).mp hI
  obtain ⟨hroot, hkeys, ⟨ha0, haKeys, haAll⟩, hb0, hbKeys, hbAll⟩ := hI'
  have hs0 := ne_of_admits hs (by decide)
  have hp0 := ne_of_admits hp (by decide)
  simp [Case.apply, cancelled, Func.call, Func.argVals, cancel, exec, GRef.path, evalSubs,
    Expr.eval, Expr.evalList, bindArgs, Effect.apply, idx_appt, idx_booked, Cond.Holds,
    Interp.removeTuple, hs0, hp0]
  -- By the dependency `s -> p`, `p` is the only party that booked the slot.
  have honly : ∀ {q}, R1 [s, q] → q = p := fun hq => h2 _ _ _ hq hreq
  have hsat : Interp.Sat [fun us => R0 us ∧ ¬us = [s], fun us => R1 us ∧ ¬us = [s, p]]
      Clinic.preds := by
    refine sat_iff.mpr ⟨fun ts hts => h0 ts hts.1, ?_, fun u q q' hq hq' => h2 u q q' hq.1 hq'.1⟩
    rintro ts ⟨hts, hne⟩
    obtain ⟨u, q, rfl, hu, hq, hA⟩ := h1 ts hts
    refine ⟨u, q, rfl, hu, hq, hA, ?_⟩
    -- the slot of another booking is not `s`
    rintro ⟨⟩
    exact hne (by rw [honly hts])
  refine ⟨hsat, ?_⟩
  rw [clinic_conforms_iff hsat]
  simp
  have none₂ : ∀ {l}, glo l = none →
      (glo.kill ["appts", s]).kill ["byParty", p, s] l = none := fun h =>
    Instance.kill_apply_of_none (Instance.kill_apply_of_none h)
  refine ⟨hroot, ?_, ⟨none₂ ha0, ?_, ?_⟩, none₂ hb0, ?_,
    fun q hq => ⟨none₂ (hbAll q hq).1, ?_, ?_⟩⟩
  · -- the top-level keys
    rintro u ⟨l, v, hv⟩
    exact hkeys u ⟨l, v, Instance.apply_of_kill_apply (p := ["appts", s]) (l := u :: l)
      (Instance.apply_of_kill_apply (p := ["byParty", p, s]) (l := u :: l) hv)⟩
  · -- the keys of `^appts`: the slot `s` is gone
    intro u hu
    have hus : u ≠ s := by rintro rfl; simp at hu
    obtain ⟨l, v, hv⟩ := hu
    obtain ⟨h₁, h₂, h₃⟩ := haKeys u ⟨l, v,
      Instance.apply_of_kill_apply (I := glo.sub "appts") (p := [s]) (l := u :: l) hv⟩
    exact ⟨h₁, h₂, h₃, hus⟩
  · -- the other appointments are unchanged
    intro u hu hA hus
    obtain ⟨h₁, h₂, q, h₃, h₄, h₅⟩ := haAll u hu hA
    refine ⟨none₂ h₁, by simpa [hus] using h₂, q, by simpa [hus] using h₃, h₄, h₅,
      fun h => absurd h hus⟩
  · -- the keys of `^byParty`
    rintro q ⟨l, v, hv⟩
    exact hbKeys q ⟨l, v,
      Instance.apply_of_kill_apply (I := glo.sub "byParty") (p := [p, s]) (l := q :: l) hv⟩
  · -- each entry of the index is a booking other than `(s, p)`
    intro u hu
    have hn : ¬ (q = p ∧ u = s) := by rintro ⟨rfl, rfl⟩; simp at hu
    obtain ⟨l, v, hv⟩ := hu
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (hbAll q hq).2.1 u ⟨l, v,
      Instance.apply_of_kill_apply (I := glo.sub "byParty") (p := [p, s]) (l := q :: u :: l) hv⟩
    -- its slot is not `s`, because only `p` booked `s` (the dependency again)
    have hus : u ≠ s := by rintro rfl; exact hn ⟨honly h₄, rfl⟩
    exact ⟨h₁, h₂, ⟨h₃, hus⟩, h₄, fun h => absurd h hus⟩
  · -- each remaining booking is still in the index
    intro u hu hA hus hBk _
    have := (hbAll q hq).2.2 u hu hA hBk
    by_cases h₁ : q = p
    · subst h₁; simpa [hus] using this
    · simpa [h₁] using this

theorem cancel_meets : cancel.Meets Clinic cancelSpec := by
  intro c hc
  simp only [cancelSpec, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  exact cancelled_holds

/-! ## Printed forms

The specifications print with the names of their sorts. -/

/--
info: BOOK(c,d,t,p)
 NEW s
 SET s=c_"^"_d_"^"_t
 IF '$DATA(^appts(s)) SET ^appts(s,"party")=p SET ^byParty(p,s)="*"
 QUIT
-/
#guard_msgs in
#eval match Print.func book with | .ok s => IO.println s | .error e => IO.println e

/--
info: SPEC BOOK(c:Code,d:Day,t:Num,p:Patient) FOR Clinic
 CASE booked
  REQUIRES 'Appt(c_"^"_d_"^"_t)
  ADDS Appt(c_"^"_d_"^"_t)
  ADDS Booked(c_"^"_d_"^"_t,p)
  ENSURES ^appts(c_"^"_d_"^"_t,"party")=p
 CASE taken
  REQUIRES Appt(c_"^"_d_"^"_t)
  PRESERVES Appt
  PRESERVES Booked
-/
#guard_msgs in
#eval IO.println (Print.spec book "Clinic" bookSpec sortNames)

/--
info: SPEC CANCEL(s:Slot,p:Party) FOR Clinic
 CASE cancelled
  REQUIRES Booked(s,p)
  REMOVES Booked(s,p)
  REMOVES Appt(s)
  ENSURES '$DATA(^appts(s)),'$DATA(^byParty(p,s))
-/
#guard_msgs in
#eval IO.println (Print.spec cancel "Clinic" cancelSpec sortNames)

/-- Printing a specification and parsing it again gives it back, once the sort names are resolved
as `mumps_spec` resolves them. -/
def roundTrip (f : Func) (spec : FuncSpec) : Bool :=
  match Parse.spec (Print.spec f "Clinic" spec sortNames) with
  | .ok t =>
    let resolve : Parse.ParamSort → Option StrSort
      | .sort c => some c
      | .named n _ => sortNames.lookup n
    t.paramSorts.map (fun (x, c) => (x, resolve c)) == spec.sorts.map (fun (x, c) => (x, some c)) &&
      t.spec.cases == spec.cases
  | .error _ => false

#guard roundTrip book bookSpec
#guard roundTrip cancel cancelSpec

/--
info: 'Examples.Appointments.book_meets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms book_meets

/--
info: 'Examples.Appointments.cancel_meets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cancel_meets

end Examples.Appointments
