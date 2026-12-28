import SchemaTypes

/-!
# Refinements with cases

A packed string often begins with a code that says what the rest of it means. Such strings have a
union of tuple sorts, one alternative for each code. A `case` in a refinement states what must hold
in each alternative, and can name the fields that only one alternative has.

The branches must cover the sort of the string, and their sorts must be told apart: by prefixes, by a
character that one contains and the other does not, or by their first characters. So exactly one
branch applies to any string.
-/

namespace Examples.Cases

open SchemaTypes SchemaTypes.Surface SchemaTypes.Surface.DSL

/-! ## A type code and what follows it

A simplified version of FileMan's field definitions. The second piece of a header begins with the
type of the field, and the meaning of the third piece depends on it: the global of the file that a
pointer `P` points to, the meanings of a set of codes `S`, or nothing for free text `F`. The sort
`tuple 'P' { t : "", … }` is that of strings that begin with `P`: an empty field, then the delimiter
`P`.

FileMan really writes the type among other letters, as in `RP200'`. `FileManDD` splits such a string
with the sorts of `Examples/Flags.lean`, and has the same rule for pointers. -/

/-- Files and fields. The target of a pointer must be a file, and the file must list the pointer in
its index `"PT"`. -/
schema Dict :=
  sort Piece = (str without '^')
  sort Pointer = tuple '^' { spec : tuple 'P' { t : "", file : num }, root : (str+ without '^'),
                             loc : Piece }
  sort Codes = tuple '^' { spec : tuple 'S' { t : "", flags : Piece }, codes : (str+ without '^'),
                           loc : Piece }
  sort Text = tuple '^' { spec : tuple 'F' { t : "", flags : Piece }, none : "", loc : Piece }
  sort Header = tuple '^' { label : (str+ without '^'), body : (Pointer | Codes | Text) }
  predicates
    File(f : num)
    Field(f : num, n : pos | File(f))
    PointedBy(g : num, f : num, n : pos | File(g), File(f), Field(f, n)) where f, n -> g
  end
  type FieldDef = (f : num) => prf File(f) => (n : pos) => prf Field(f, n) => {
    "0" : { h : Header | case h.body of
      | Pointer p => File(p.spec.file), PointedBy(p.spec.file, f, n)
      | _ => true }
  }
  in
  { DD : { [f : num] File(f) : {
      "0" : {
        @ : str,
        "PT" : { [g : num, n : pos] File(g), Field(g, n), PointedBy(f, g, n) : "" }
      },
      [n : pos] Field(f, n) : (FieldDef f n)
  } } }

theorem loc_file : Dict.locate 0 = [.field "DD", .comp 0] := by decide
theorem loc_pointedBy : Dict.locate 2 =
    [.field "DD", .comp 0, .field "0", .field "PT", .comp 1, .comp 2] := by decide

/-- If the definition of a field is that of a pointer to the file `g`, the index of `g` contains
the field. In MUMPS, `g` is `$EXTRACT($PIECE(v,"^",2),2,99)`. -/
theorem pointer_indexed {ρ : Interp} {glo : Instance} (hρ : ρ.Sat Dict.preds)
    (hI : Dict.Conforms ρ glo) {f n v : String} (hfile : ρ.get 0 [f]) (hfield : ρ.get 1 [f, n])
    (hv : glo ["DD", f, n, "0"] = some v)
    (hp : Dict.Pointer.Admits (projStr ['^'] none v)) :
    glo.Active ["DD", projStr ['P'] none (projStr ['^'] (some '^') v), "0", "PT", f, n] := by
  have hN := (Dict.conforms_iff Dict.normalize_eq hρ glo).mp hI
  have hadm : isCanon false f.toList = true ∧ isCanon true n.toList = true := by
    simpa [PredSig.sorts] using ((hρ.get (i := 1) (P := "Field") rfl).2.1 [f, n] hfield).1
  simp only [Dict.normalForm, NTy.Mem.record_iff] at hN
  have hdd := hN.2.2 _ (List.mem_singleton_self _)
  rw [NTy.Mem.dict_iff] at hdd
  have hf := hdd.2.2 f (by simpa using hadm.1) (by simpa using hfile) trivial
  rw [NTy.Mem.node_iff] at hf
  have hn := hf.2.2.2 _ (List.mem_singleton_self _) n (by simpa using hadm.2)
    (by simpa using hfield) trivial
  rw [NTy.Mem.record_iff] at hn
  have h0 := hn.2.2 _ (List.mem_singleton_self _)
  rw [NTy.Mem.refine_iff] at h0
  obtain ⟨v', hv', -, hcase⟩ := h0
  obtain rfl : v = v' := by
    have := congrFun hv' []
    simpa [hv] using this
  -- the branch for pointers is the one that applies
  simp only [List.forall_mem_cons, NClause.holds_cases] at hcase
  have hpt : ρ.get 2 [projStr ['P'] none (projStr ['^'] (some '^') v), f, n] := by
    have h := (hcase.1.1 hp).2.1
    simpa [projStr_projStr] using h
  simpa [loc_pointedBy, Obs.Seg.inst] using
    (Dict.observe Dict.observable hρ hI (i := 2) rfl
      ((hρ.get (i := 2) (P := "PointedBy") rfl).2.1 _ hpt).1).mp hpt

/-! ## Nesting, and what is in scope

A branch may contain another `case`. A `case` that is not at the end of the refinement is put in
parentheses. The formulas before a `case` are available in its branches. The variable of a branch
is another name for the same string, but proofs are compared by name: `P(h)` does not prove `P(a)`,
so the last formula of the branch `A` is about `h`. -/

/-- A `case` in a branch, a literal alternative, a variable that shadows another, and formulas
before and after. -/
schema (unobservable) Nested :=
  sort A = tuple ':' { k : "A", v : ("x" | "y") }
  sort B = tuple ':' { k : "B", w : str }
  predicates
    P(x : str)
    Q(x : str | P(x))
  end
  { r : { h : (A | B) | P(h),
      (case h of
        | A a => (case a.v of | "x" => P("q") | "y" z => P(z), Q(z)), Q(h)
        | B h => P(h.w)),
      Q(h) } }

/--
info: predicates P(x : str) Q(x : str | P(x)) end { r : { h : (tuple ':' { k : "A", v : ("x" | "y") } | tuple ':' { k : "B", w : str }) | P(h), (case h of | tuple ':' { k : "A", v : ("x" | "y") } a => (case a.v of | "x" => P("q") | "y" z => P(z), Q(z)), Q(h) | tuple ':' { k : "B", w : str } h' => P(h'.w)), Q(h) } }
-/
#guard_msgs in
#eval IO.println (toString Nested)

-- In the normal form the variables of the branches are gone, but the printer brings them back. In
-- a branch, a formula about the string is shown with the variable of the branch.
/--
info: {
  r : { h : (tuple ':' { k : "A", v : ("x" | "y") } | tuple ':' { k : "B", w : str }) | P(h), (case h of | tuple ':' { k : "A", v : ("x" | "y") } a => (case a.v of | "x" => P("q") | "y" z => P(z), Q(z)), Q(a) | tuple ':' { k : "B", w : str } h' => P(h'.w)), Q(h) }
}
-/
#guard_msgs in
#eval IO.println Nested.showNormalForm

-- The variable of a branch may be omitted or `_`, and `| _` stands for the alternatives that remain.
example : (st% { h : ("a" | "b" | "c") | case h of | "a" _ => true | _ => true } : Ty) =
    st% { h : ("a" | "b" | "c") | case h of | "a" => true | "b" => true | "c" => true } := rfl

-- A branch may cover several alternatives, whose common fields can be used.
/-- info: schema of kind ** -/
#guard_msgs in
#check_schema
  sort A = tuple ':' { k : "A", v : str }
  sort B = tuple ':' { k : "B", v : str }
  predicates P(x : str) end
  { r : { h : (A | B | "none") | case h of | (A | B) x => P(x.v) | "none" => true } }

-- The root of a node with children may have cases too.
/-- info: schema of kind ** -/
#guard_msgs in
#check_schema
  predicates P(x : str) end
  { @ : { h : ("a" | "b") | case h of | "a" x => P(x) | _ => true }, c : str }

/-! ## Exactly one branch applies

`Branch.unique` and `StrSort.Le.branch` say that at most one and at least one branch applies, for
any `case` that the checker accepts. So a `case` means the clauses of that branch
(`Clause.holds_case`). -/

example {ρ : Interp} {η : Env} {bs : List (Branch Clause)} {c : StrSort} {s : String}
    (hc : c ≤ Branch.sort bs)
    (hd : (bs.map (·.c)).Pairwise (fun c d => c.separate d = true)) (hs : c.Admits s) (i : Nat)
    (hi : η[i]? = some (.str s)) :
    ∃ b ∈ bs, b.c.Admits s ∧
      ((Clause.cases (.var i) bs).Holds ρ η ↔ ∀ ψ ∈ b.body, ψ.Holds ρ (.str s :: η)) := by
  obtain ⟨b, hb, hbs⟩ := hc.branch hs
  exact ⟨b, hb, hbs, Clause.holds_case (by simpa using hi) hd hb hbs⟩

/-! ## Errors -/

/-- error: in field r: in the refinement { h : ("a" | "b" | "c") | case h of | "a" => true }: the case on h has no branch for "b" or "c" -/
#guard_msgs in
#check_schema { r : { h : ("a" | "b" | "c") | case h of | "a" => true } }

-- Branches that may both apply.
/-- error: in field r: in the refinement { h : ("a" | "b") | case h of | "a" => true | str => true }: the branches of the case on h are not told apart: those for "a" and str may both apply (the string "a" begins with the prefix "") -/
#guard_msgs in
#check_schema { r : { h : ("a" | "b") | case h of | "a" => true | str => true } }

/-- error: the other branches cover every string of the case, so the branch '_' covers nothing -/
#guard_msgs in
#check_schema { r : { h : ("a" | "b") | case h of | "a" => true | "b" => true | _ => true } }

/-- error: a case has at most one branch '_' -/
#guard_msgs in
#check_schema { r : { h : ("a" | "b") | case h of | "a" => true | _ => true | _ => true } }

/-- error: 'P' is a predicate; a case needs a string -/
#guard_msgs in
#check_schema
  predicates P(x : str) end
  { r : { h : str | case P of | _ => true } }

/-- error: a case needs a variable or a field of one -/
#guard_msgs in
#check_schema { r : { h : str | case "a" of | "a" => true } }

-- Only the alternative `A` has the field `v`.
/-- error: 'h' has no field 'v': its sort is (tuple ':' { k : "A", v : str } | tuple ':' { k : "B", w : str }), whose fields are k -/
#guard_msgs in
#check_schema
  sort A = tuple ':' { k : "A", v : str }
  sort B = tuple ':' { k : "B", w : str }
  predicates P(x : str) end
  { r : { h : (A | B) | P(h.v) } }

-- A formula in a branch is not available after the `case`.
/-- error: in field r: in the refinement { h : ("a" | "b") | (case h of | "a" => P(h) | "b" => P(h)), Q(h) }: Q(h) requires a proof of P(h), which is not in the context (the context contains no proofs) -/
#guard_msgs in
#check_schema
  predicates P(x : str) Q(x : str | P(x)) end
  { r : { h : ("a" | "b") | (case h of | "a" => P(h) | "b" => P(h)), Q(h) } }

/-- error: in field r: in the refinement { h : ("a" | "b") | case h of | "a" x => Q(x) | "b" => true }: in the branch for "a": Q(x) requires a proof of P(x), which is not in the context (the context contains no proofs) -/
#guard_msgs in
#check_schema
  predicates P(x : str) Q(x : str | P(x)) end
  { r : { h : ("a" | "b") | case h of | "a" x => Q(x) | _ => true } }

/-! `case` and `of` are not reserved. -/

example : (fun of case : Nat => of + case) 1 2 = 3 := rfl

end Examples.Cases
