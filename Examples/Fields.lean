import SchemaTypes

/-!
# Fields of tuples in formulas

If `x` has a sort of tuples with a field `ℓ`, the atom `x.ℓ` stands for that field of `x`, so a
formula can speak about a part of a packed string. This file tests where such atoms may occur, which
sorts have fields, what the atoms denote, how they are printed, and the error messages.

A refinement `{ x : c | φ₁, …, φₖ }` may have several formulas. Each may use the proofs of the ones
before it, as the guards of a dictionary may.
-/

namespace Examples.Fields

open SchemaTypes SchemaTypes.Surface SchemaTypes.Surface.DSL

/-! ## A refinement over a packed string

An order line is packed as `product^site;shelf`. The product must be one that the site stocks. The
predicate `Stock` requires proofs that its arguments are a product and a site, which come from the
first two formulas. -/

/-- Order lines that refer to products, sites, and the stock of a product at a site. -/
schema Orders :=
  sort Code = (str+ without '^', ';')
  sort Place = tuple ';' { site : Code, shelf : str+ }
  sort Line = tuple '^' { product : Code, place : Place }
  predicates
    Product(p : Code)
    Site(s : Code)
    Stock(p : Code, s : Code | Product(p), Site(s))
    Order(o : str+)
  end
  type LineOf = { l : Line | Product(l.product), Site(l.place.site), Stock(l.product, l.place.site) }
  in {
    products : { [p : Code] Product(p) : {
      name : str,
      stock : { [s : Code] Site(s), Stock(p, s) : num }
    } },
    sites : { [s : Code] Site(s) : "" },
    orders : { [o : str+] Order(o) : LineOf }
  }

/--
info: {
  products : { [p : (str+ without '^', ';')] Product(p) : {
    name : str,
    stock : { [s : (str+ without '^', ';')] Site(s), Stock(p, s) : num }
  } },
  sites : { [s : (str+ without '^', ';')] Site(s) : "" },
  orders : { [o : str+] Order(o) : /- in LineOf -/ { l : tuple '^' { product : (str+ without '^', ';'), place : tuple ';' { site : (str+ without '^', ';'), shelf : str+ } } | Product(l.product), Site(l.place.site), Stock(l.product, l.place.site) } }
}
-/
#guard_msgs in
#eval IO.println Orders.showNormalForm

theorem loc_stock :
    Orders.locate 2 = [.field "products", .comp 0, .field "stock", .comp 1] := by decide
theorem loc_order : Orders.locate 3 = [.field "orders", .comp 0] := by decide

/-- In every conforming database, the product of an order is in stock at the site of the order: the
two pieces of the line are subscripts of a node that holds data. MUMPS code that has read an order
line may follow the reference without testing it. -/
theorem order_in_stock {ρ : Interp} {glo : Instance} (hρ : ρ.Sat Orders.preds)
    (hI : Orders.Conforms ρ glo) {o : String} (ho : glo.Active ["orders", o]) :
    ∃ v, glo ["orders", o] = some v ∧ Orders.Line.Admits v ∧
      glo.Active ["products", projStr [] (some '^') v, "stock", projStr ['^'] (some ';') v] := by
  have hN := (Orders.conforms_iff Orders.normalize_eq hρ glo).mp hI
  simp only [Orders.normalForm, NTy.Mem.record_iff] at hN
  have horders := hN.2.2 _ (.tail _ (.tail _ (.head _)))
  rw [NTy.Mem.dict_iff] at horders
  obtain ⟨hne, hadm, hg⟩ := horders.2.1 o (by simpa using ho)
  have h := horders.2.2 o hadm hg trivial
  rw [NTy.Mem.refine_iff] at h
  obtain ⟨v, hv, hline, hφ⟩ := h
  have hstock : ρ.get 2 [projStr [] (some '^') v, projStr ['^'] (some ';') v] := by
    simp only [List.forall_mem_cons] at hφ
    simpa [projStr_projStr] using hφ.2.2.1
  refine ⟨v, by simpa using congrFun hv [], hline, ?_⟩
  simpa [loc_stock, Obs.Seg.inst] using
    (Orders.observe Orders.observable hρ hI (i := 2) rfl
      ((hρ.get (i := 2) (P := "Stock") rfl).2.1 _ hstock).1).mp hstock

/-! ## What a field denotes -/

-- If all the delimiters are the same, a field is a `$PIECE`.
example : projStr [] (some '^') "SKILL^3.01A^^SX;0" = "SKILL" := by decide
example : projStr ['^'] (some '^') "SKILL^3.01A^^SX;0" = "3.01A" := by decide
example : projStr ['^', '^'] (some '^') "SKILL^3.01A^^SX;0" = "" := by decide
-- The delimiters may differ, and the last field extends to the end of the string.
example : projStr ['^', '^', '^'] (some ';') "SKILL^3.01A^^SX;0" = "SX" := by decide
example : projStr ['^', '^', '^', ';'] none "SKILL^3.01A^^0;1^K:X=1 X" = "1^K:X=1 X" := by decide

/-- The field has the sort that the tuple gives it. -/
example {s : String} (h : Orders.Line.Admits s) :
    Orders.Code.Admits (projStr [] (some '^') s) :=
  StrSort.proj_admits (by decide) h

/-! ## Where fields may occur

In guards, in the requirements of a predicate or of a type operator, and as arguments of type
operators. -/

/-- Edges of a graph, each stored under a packed pair of nodes. -/
schema (unobservable) Graph :=
  sort Name = (str+ without '^')
  sort Pair = tuple '^' { src : Name, tgt : Name }
  predicates
    Node(x : Name)
    Edge(e : Pair | Node(e.src), Node(e.tgt))
  end
  type Label = (x : Name) => prf Node(x) => { near : { y : Name | Node(y) } }
  type Ends = (e : Pair) => prf Node(e.src) => prf Node(e.tgt) => {
    start : (Label e.src), stop : (Label e.tgt)
  }
  in {
    nodes : { [x : Name] Node(x) : str },
    edges : { [e : Pair] Node(e.src), Node(e.tgt), Edge(e) : (Ends e) }
  }

/--
info: predicates Node(x : (str+ without '^')) Edge(e : tuple '^' { src : (str+ without '^'), tgt : (str+ without '^') } | Node(e.src), Node(e.tgt)) end type Label = (x : (str+ without '^')) => prf Node(x) => { near : { y : (str+ without '^') | Node(y) } } type Ends = (e : tuple '^' { src : (str+ without '^'), tgt : (str+ without '^') }) => prf Node(e.src) => prf Node(e.tgt) => { start : (Label e.src), stop : (Label e.tgt) } in { nodes : { [x : (str+ without '^')] Node(x) : str }, edges : { [e : tuple '^' { src : (str+ without '^'), tgt : (str+ without '^') }] Node(e.src), Node(e.tgt), Edge(e) : (Ends e) } }
-/
#guard_msgs in
#eval IO.println (toString Graph)

/-! ## Which sorts have fields

Tuples, tuples `without` some characters, and unions all of whose alternatives have the field in the
same place. -/

/-- The kind and the number of a party can be read whichever kind of party it is. -/
schema (unobservable) Parties :=
  sort Id = (str+ without ':')
  sort Kind = | "P" | "S"
  sort Party = | tuple ':' { kind : "P", id : Id } | tuple ':' { kind : "S", id : Id }
  predicates
    Person(i : Id)
    Open(k : Kind)
  end
  { parties : { [p : Party] Person(p.id), Open(p.kind) : str },
    plain : { [p : (Party without '^')] Person(p.id) : str } }

/-- error: 'p' has no field 'dept': its sort is (tuple ':' { kind : "P", id : (str without ':') } | tuple ':' { kind : "S", id : (str without ':'), dept : str }), whose fields are kind -/
#guard_msgs in
#check_schema
  sort Id = (str without ':')
  sort Party = | tuple ':' { kind : "P", id : Id } | tuple ':' { kind : "S", id : Id, dept : str }
  predicates Dept(d : str) end
  { d : { p : Party | Dept(p.dept) } }

/-! ## Names do not matter

A field is recorded by its place, that is, by the delimiters around it. So an operator over one
sort of tuples can be applied to a variable of a smaller sort whose fields have other names. The
normal form shows the names of the variable's own sort. -/

/-- `T` reads `b`, which is the field `v` of its argument. -/
schema (unobservable) Renamed :=
  sort E = tuple '^' { a : (str without '^'), b : str }
  sort D = tuple '^' { u : "x", v : str }
  predicates N(x : str) M(x : str | N(x)) end
  type T = (e : E) => prf N(e.b) => { y : str | M(e.b) }
  in { d : { [k : D] N(k.v) : (T k) } }

/--
info: {
  d : { [k : tuple '^' { u : "x", v : str }] N(k.v) : /- in T -/ { y : str | M(k.v) } }
}
-/
#guard_msgs in
#eval IO.println Renamed.showNormalForm

/-- The fact behind this (`StrSort.Le.proj`): a well-formed subsort has the fields of its supersorts. -/
example : ∃ c, Renamed.D.proj (.piece ['^'] none) = some c ∧ c ≤ .str :=
  StrSort.Le.proj (c := Renamed.D) (d := Renamed.E) (by decide) Renamed.D.wf (by decide)

/-! ## Errors -/

/-- error: 'e' has no field 'c': its sort is tuple '^' { a : (str without '^'), b : str }, whose fields are a, b -/
#guard_msgs in
#check_schema
  sort E = tuple '^' { a : (str without '^'), b : str }
  predicates N(x : str) end
  { d : { e : E | N(e.c) } }

/-- error: 'e.a' has no field 'b': its sort is (str without '^'), which is not a sort of tuples -/
#guard_msgs in
#check_schema
  sort E = tuple '^' { a : (str without '^'), b : str }
  predicates N(x : str) end
  { d : { e : E | N(e.a.b) } }

/-- error: 'N' is a predicate, so it has no field 'c' -/
#guard_msgs in
#check_schema
  predicates N(x : str) end
  { d : { e : str | N(N.c) } }

/-- error: unbound index variable 'z' in 'z.c' -/
#guard_msgs in
#check_schema
  predicates N(x : str) end
  { d : { e : str | N(z.c) } }

-- The sort of a field is checked against the sort of the formal.
/-- error: in field d: in the refinement { e : tuple '^' { a : (str without '^'), b : str } | N(e.b) }: argument e.b of N(e.b) has sort str, which is not a subsort of num -/
#guard_msgs in
#check_schema
  sort E = tuple '^' { a : (str without '^'), b : str }
  predicates N(x : num) end
  { d : { e : E | N(e.b) } }

-- A formula may use the proofs of the formulas before it, not of those after it.
/-- error: in field d: in the refinement { e : tuple '^' { a : (str without '^'), b : str } | M(e.b), N(e.b) }: M(e.b) requires a proof of N(e.b), which is not in the context (the context contains no proofs) -/
#guard_msgs in
#check_schema
  sort E = tuple '^' { a : (str without '^'), b : str }
  predicates N(x : str) M(x : str | N(x)) end
  { d : { e : E | M(e.b), N(e.b) } }

-- The proof must be about the same field.
/-- error: in field d: in the refinement { e : tuple '^' { a : (str without '^'), b : str } | N(e.a), M(e.b) }: M(e.b) requires a proof of N(e.b), which is not in the context (the context contains proofs of N(e.a)) -/
#guard_msgs in
#check_schema
  sort E = tuple '^' { a : (str without '^'), b : str }
  predicates N(x : str) M(x : str | N(x)) end
  { d : { e : E | N(e.a), M(e.b) } }

-- A predicate that guards a dictionary only through a field of its key is not read by one `$DATA`:
-- the rest of the key is unknown.
/-- error: N is not observable: the dictionary at ^d(k) is guarded by N, but its location also depends on k, which N does not determine -/
#guard_msgs in
schema Hidden :=
  sort E = tuple '^' { a : (str+ without '^'), b : str+ }
  predicates N(x : str+) end
  { d : { [k : E] N(k.b) : str } }

end Examples.Fields
