import SchemaTypes

/-!
# Schemas that do not kind check

These are the kind errors of `SchemaTypes/Tests/reject` in the F# implementation, plus a few more.
-/

namespace Examples.Reject

open SchemaTypes.Surface

-- P takes two strings but is applied to one.
/-- error: in field d: in the dictionary over x: P takes 2 string argument(s), but is applied to 1 in P(x) -/
#guard_msgs in
#check_schema
  predicates
    P(a : str, b : str)
  end
  in { d : { [x : str] P(x) : str } }

-- T requires a proof of A(k), which is not in context.
/-- error: in field d: in the dictionary over k: in (T k): a proof of A(k) is required, but it is not in the context (the context contains no proofs) -/
#guard_msgs in
#check_schema
  predicates
    A(a : str)
  end
  type T = (x : str) => prf A(x) => { r : { y : str | A(y) } }
  in { d : { [k : str] : (T k) } }

-- CardId(c, k) requires a proof of CustId(c), which is not in context.
/-- error: in field cards: in the dictionary over c: in the dictionary over k: CardId(c, k) requires a proof of CustId(c), which is not in the context (the context contains no proofs) -/
#guard_msgs in
#check_schema
  predicates
    CustId(cust : str)
    CardId(cust : str, card : str | CustId(cust))
  end
  in { cards : { [c : str] : { [k : str] CardId(c, k) : str } } }

-- Keyed expects a unary predicate, but Q is binary.
/-- error: in field d: in (Keyed Q): Q has sort pred (a : str, b : str), which is not a subsort of pred (x : str) -/
#guard_msgs in
#check_schema
  predicates
    Q(a : str, b : str)
  end
  type Keyed = (P : pred (x : str)) => { [k : str] P(k) : str }
  in { d : (Keyed Q) }

-- Q requires a proof that the predicate Keyed expects does not.
/-- error: in field d: in (Keyed Q): Q has sort pred (a : str | A(a)), which is not a subsort of pred (x : str) -/
#guard_msgs in
#check_schema
  predicates
    A(a : str)
    Q(a : str | A(a))
  end
  type Keyed = (P : pred (x : str)) => { [k : str] P(k) : str }
  in { d : (Keyed Q) }

-- Keyed expects a predicate requiring a proof of A(x), but Q requires none.
/-- error: in field d: in (Keyed Q): Q has sort pred (a : str), which is not a subsort of pred (x : str | A(x)) -/
#guard_msgs in
#check_schema
  predicates
    A(a : str)
    Q(a : str)
  end
  type Keyed = (P : pred (x : str | A(x))) => { [k : str] A(k) : { [j : str] P(k) : str } }
  in { d : (Keyed Q) }

-- The proof of P(x) is about the outer x, but R is applied to the inner x.
/-- error: in field d: in the dictionary over x: in the dictionary over x: in field r: in the refinement { y : str | R(x) }: R(x) requires a proof of P(x), which is not in the context (the context contains proofs of Q(x), P(x✝)) -/
#guard_msgs in
#check_schema
  predicates
    P(a : str)
    Q(a : str)
    R(a : str | P(a))
  end
  in { d : { [x : str] P(x) : { [x : str] Q(x) : { r : { y : str | R(x) } } } } }

-- x is a string, not a predicate.
/-- error: in field d: in the dictionary over x: in the dictionary over y: x is applied as a predicate in x(y), but it has sort str -/
#guard_msgs in
#check_schema
  in { d : { [x : str] : { [y : str] x(y) : str } } }

-- Q is not bound.
/-- error: unbound index variable 'Q' -/
#guard_msgs in
#check_schema
  predicates
    P(a : str)
  end
  in { d : { [x : str] Q(x) : str }, e : { [y : str] P(z) : str } }

-- A literal argument of the wrong sort.
/-- error: in field d: in field r: in the refinement { y : str | P(y) }: argument y of P(y) has sort str, which is not a subsort of "x" -/
#guard_msgs in
#check_schema
  predicates
    P(a : "x")
  end
  in { d : { r : { y : str | P(y) } } }

-- A type operator is not a schema.
/-- error: the schema has kind * -> *, which is not a subkind of * -/
#guard_msgs in
#check_schema (V :: *) => { v : V }

-- Records must have distinct labels.
/-- error: duplicate field label 'a' -/
#guard_msgs in
#check_schema { a : str, a : str }

-- Proofs cannot be passed explicitly.
/-- error: 'x' names a proof. Proofs cannot be passed explicitly: proof parameters are discharged automatically when an index is applied -/
#guard_msgs in
#check_schema
  predicates
    A(a : str)
  end
  type T = (pf : prf A("k")) => str
  in { d : (x : prf A("k")) => (T x) }

-- An index variable used as a type.
/-- error: 'k' is an index variable, not a type. An index-to-type operator is applied to an index by writing (T k) -/
#guard_msgs in
#check_schema { [k : str] : k }

-- A guard of a subset dictionary needs the same proofs as a guard of a total one.
/-- error: in field d: in the dictionary over c: in the dictionary over k: CardId(c, k) requires a proof of CustId(c), which is not in the context (the context contains no proofs) -/
#guard_msgs in
#check_schema
  predicates
    CustId(cust : str)
    CardId(cust : str, card : str | CustId(cust))
  end
  in { d : { [c, k : str] in CardId(c, k) : str } }

-- The predicates of a schema must have distinct names.
/-- error: duplicate predicate 'P' -/
#guard_msgs in
#check_schema
  predicates
    P(a : str)
    P(b : str)
  end
  in { d : { [x : str] P(x) : str } }

-- A requirement in a predicate declaration is checked against the predicates declared before it.
/-- error: in the declaration of B: in the signature pred (b : str | A(b, b)): A takes 1 string argument(s), but is applied to 2 in A(b, b) -/
#guard_msgs in
#check_schema
  predicates
    A(a : str)
    B(b : str | A(b, b))
  end
  in { d : { [x : str] A(x) : str } }

-- A declaration cannot mention a predicate declared after it.
/-- error: unbound index variable 'B' -/
#guard_msgs in
#check_schema
  predicates
    A(a : str | B(a))
    B(b : str)
  end
  in { d : { [x : str] B(x) : str } }

-- `str` is not a subsort of `str+`, since it admits the empty string.
/-- error: in field d: in the dictionary over x: argument x of Code(x) has sort str, which is not a subsort of str+ -/
#guard_msgs in
#check_schema
  predicates Code(c : str+) end
  in { d : { [x : str] Code(x) : str } }

-- Nor is the empty literal.
/--
error: in field e: in the refinement { y : str | Code("") }: argument "" of Code("") has sort "", which is not a subsort of str+
-/
#guard_msgs in
#check_schema
  predicates Code(c : str+) end
  in { d : { [x : str+] Code(x) : str }, e : { y : str | Code("") } }

/-! ## Observability

`#check_schema` only kind checks. The `schema` command also requires every predicate to be
observable. -/

section Observability

open SchemaTypes.Surface.DSL

-- A customer with no cards stores nothing, so `CustId` cannot be read off the database.
/--
error: CustId is not observable: the values of the dictionary at ^customers(c) are not populated, so an entry may store nothing
-/
#guard_msgs in
schema customersWithoutData :=
  predicates CustId(c : str) end
  in { customers : { [c : str] CustId(c) : { cards : { [k : str] : str } } } }

-- The tags are stored only under the items that carry them.
/--
error: Tag is not observable: the dictionary at ^items(i,"tags",t) is guarded by Tag, but its location also depends on i, which Tag does not determine
-/
#guard_msgs in
schema tagsUnderItems :=
  predicates Tag(t : str) end
  in { items : { [i : str] : { tags : { [t : str] Tag(t) : "*" } } } }

-- A subset dictionary may be empty, whatever the codes are.
/--
error: Code is not observable: the dictionary at ^codes(c) is a subset dictionary (written with `in`), so it need not have an entry for every tuple of Code
-/
#guard_msgs in
schema subsetOnly :=
  predicates Code(c : str) end
  in { codes : { [c : str] in Code(c) : "*" } }

-- `Code("")` may hold, but `""` is never a key.
/--
error: Code is not observable: the key sort of the dictionary at ^codes(c) does not admit every value of c
-/
#guard_msgs in
schema keySort :=
  predicates Code(c : str) end
  in { codes : { [c : str+] Code(c) : "*" } }

-- `Store(r, s)` may hold when `Region(r)` does not; then `^regions(r)` has no entry. Declaring
-- `Store(r : str, s : str | Region(r))` fixes it (`Accept.regions`).
/--
error: Store is not observable: the guard Region(r) of the dictionary at ^regions(r) does not follow from Store(r, s) and the requirements of Store
-/
#guard_msgs in
schema unjustifiedGuard :=
  predicates Region(r : str) Store(r : str, s : str) end
  in { regions : { [r : str] Region(r) : { name : str, stores : { [s : str] Store(r, s) : "*" } } } }

-- The only dictionary guarded by `Flag` stores the flags that are "on".
/--
error: Flag is not observable: the dictionary at ^flags(f) is guarded by Flag, but not with distinct keys as its arguments
-/
#guard_msgs in
schema literalArg :=
  predicates Flag(f : str, v : str) end
  in { flags : { [f : str] Flag(f, "on") : "*" } }

-- `Code` constrains a value, but keys no dictionary.
/--
error: Code is not observable: no dictionary is guarded by Code
-/
#guard_msgs in
schema noDictionary :=
  predicates Code(c : str) end
  in { code : { c : str | Code(c) } }

-- The check runs on the normal form, so it sees through type definitions. The message names the
-- definition in which the dictionary was written.
/--
error: Code is not observable: the dictionary at ^codes(c), written in type Keyed, is a subset dictionary (written with `in`), so it need not have an entry for every tuple of Code
-/
#guard_msgs in
schema keyedSubset :=
  predicates Code(c : str) end
  type Keyed = (P : pred (x : str)) => { [k : str] in P(k) : "*" }
  in { codes : (Keyed Code) }

-- The guard `P(t)` of `Tagged` is reported as `Tag`, the predicate passed for `P`.
/--
error: Tag is not observable: the dictionary at ^items(i,"tags",t), written in type Tagged, is guarded by Tag, but its location also depends on i, which Tag does not determine
-/
#guard_msgs in
schema tagsInDefinition :=
  predicates Tag(t : str) end
  type Tagged = (P : pred (x : str)) => { tags : { [t : str] P(t) : "*" } }
  in { items : { [i : str] : (Tagged Tag) } }

-- Opting out.
schema (unobservable) customersWithoutData' :=
  predicates CustId(c : str) end
  in { customers : { [c : str] CustId(c) : { cards : { [k : str] : str } } } }

/-- info: false -/
#guard_msgs in
#eval customersWithoutData'.observable

end Observability

/-! ## Normal forms

The normalizer checks the argument of each index abstraction it applies, since the normal form no
longer contains the abstraction (`argOk`). The kind checker rejects these types first; `st%` skips
it. -/

-- `"b"` is not of the sort `"a"`.
/-- info: false -/
#guard_msgs in
#eval (Schema.mk [] (st% (((x : "a") => { v : str }) "b"))).normalize.isSome

/-- info: true -/
#guard_msgs in
#eval (Schema.mk [] (st% (((x : "a") => { v : str }) "a"))).normalize.isSome

/-! ## Functional dependencies -/

-- A functional dependency relates the formals of its own predicate.
/-- error: 'x' is not a formal of the signature; a functional dependency relates the formals of its own predicate -/
#guard_msgs in
#check_schema
  predicates
    P(a : str, b : str) where a -> x
  end
  in { d : { [a, b : str] P(a, b) : "*" } }

-- Keyed expects a predicate in which the first formal determines the second; Q has no dependency.
/-- error: in field d: in (Keyed Q): Q has sort pred (a : str, b : str), which is not a subsort of pred (x : str, y : str) where x -> y -/
#guard_msgs in
#check_schema
  predicates
    Q(a : str, b : str)
  end
  type Keyed = (P : pred (x : str, y : str) where x -> y) => { [k, v : str] P(k, v) : "*" }
  in { d : (Keyed Q) }

-- A dependency in the other direction does not do.
/-- error: in field d: in (Keyed Q): Q has sort pred (a : str, b : str) where b -> a, which is not a subsort of pred (x : str, y : str) where x -> y -/
#guard_msgs in
#check_schema
  predicates
    Q(a : str, b : str) where b -> a
  end
  type Keyed = (P : pred (x : str, y : str) where x -> y) => { [k, v : str] P(k, v) : "*" }
  in { d : (Keyed Q) }

-- `a, b -> c` does not give `a -> c`: the left-hand side needs both formals.
/-- error: in field d: in (Keyed Q): Q has sort pred (a : str, b : str, c : str) where a, b -> c, which is not a subsort of pred (x : str, y : str, z : str) where x -> z -/
#guard_msgs in
#check_schema
  predicates
    Q(a : str, b : str, c : str) where a, b -> c
  end
  type Keyed = (P : pred (x : str, y : str, z : str) where x -> z) =>
    { [x, y, z : str] P(x, y, z) : "*" }
  in { d : (Keyed Q) }

-- The elaborator never produces a dependency with an empty side, but the abstract syntax can.
/-- info: in the declaration of P: in the signature pred (a : str) where  -> a: a functional dependency must have formals on both sides of the arrow, and only formals -/
#guard_msgs in
#eval match checkSchema
    { preds := [("P", { formals := [("a", .str)], reqs := [], fds := [⟨[], [0]⟩] })],
      body := .record [("d", .dict "a" .str .total [.app ⟨.glob 0, [.var 0]⟩] (.refine "_" .str []))] } with
  | .ok _ => IO.println "ok"
  | .error e => IO.println e

/-! ## Tuple, union and `without` sorts -/

-- A field may contain the delimiter that follows it, so the tuple cannot be split.
/-- error: in the dictionary over k: the string sort tuple '|' { a : str, b : str } is not well formed: the field a of sort str may contain its delimiter '|', so a tuple cannot be split into its fields -/
#guard_msgs in
#check_schema { [k : tuple '|' { a : str, b : str }] : str }

-- The same, in a definition: the error is reported there, even if the sort is unused.
/-- error: in the definition of Pair: the string sort tuple '|' { a : (str without ';'), b : str } is not well formed: the field a of sort (str without ';') may contain its delimiter '|', so a tuple cannot be split into its fields -/
#guard_msgs in
#check_schema sort Pair = tuple '|' { a : (str without ';'), b : str } str

-- An alternative with no known prefix overlaps every other.
/-- error: in the definition of U: the string sort (str | "x") is not well formed: the alternatives str and "x" of a union may admit the same string (the string "x" begins with the prefix ""), and neither has a character that the other excludes -/
#guard_msgs in
#check_schema sort U = (str | "x") { [k : U] : str }

-- `P:…` and `P:…` overlap, whatever follows the prefix.
/-- error: in the definition of U: the string sort (tuple ':' { k : "P", a : (str without ':') } | tuple ':' { k : "P", b : str+ }) is not well formed: the alternatives tuple ':' { k : "P", a : (str without ':') } and tuple ':' { k : "P", b : str+ } of a union may admit the same string (the prefixes "P:" and "P:" overlap), and neither has a character that the other excludes -/
#guard_msgs in
#check_schema
  sort U = (tuple ':' { k : "P", a : (str without ':') } | tuple ':' { k : "P", b : str+ })
  { [k : U] : str }

-- The union is checked where it is used, as a formal of a predicate.
/-- error: in the declaration of P: in the signature pred (k : ("a" | "a")): the string sort ("a" | "a") is not well formed: the alternatives "a" and "a" of a union may admit the same string (both are the string "a"), and neither has a character that the other excludes -/
#guard_msgs in
#check_schema
  predicates
    P(k : ("a" | "a"))
  end
  { d : { [k : str] P(k) : str } }

/-- error: unknown string sort 'Code'; a sort is defined with 'sort Code = …' at the beginning of a schema -/
#guard_msgs in
#check_schema { [k : Code] : str }

/-- error: duplicate sort 'A' -/
#guard_msgs in
#check_schema sort A = str sort A = str+ { [k : A] : str }

/-- error: the tuple has the delimiter '|' between all of its fields, so the field 'a' cannot give its own -/
#guard_msgs in
#check_schema { [k : tuple '|' { a : "x" : ';', b : str }] : str }

/-- error: the field 'a' needs a delimiter: write 'a : c : δ', or give one delimiter for the whole tuple after 'tuple' -/
#guard_msgs in
#check_schema { [k : tuple { a : "x", b : str }] : str }

/-- error: the last field of a tuple is not followed by a delimiter -/
#guard_msgs in
#check_schema { [k : tuple { a : "x" : '|', b : str : ';' }] : str }

/-- error: duplicate tuple field 'a' -/
#guard_msgs in
#check_schema { [k : tuple '|' { a : "x", a : str }] : str }

-- A key of sort `str` is not a code: `str` is not a subsort of `(str+ without '^')`.
/-- error: in field d: in the dictionary over k: argument k of Code(k) has sort str, which is not a subsort of (str+ without '^') -/
#guard_msgs in
#check_schema
  sort C = (str+ without '^')
  predicates
    Code(c : C)
  end
  { d : { [k : str] Code(k) : str } }

-- `Q-Pred` is contravariant in the formals: a predicate over codes cannot be passed where one over
-- all strings is expected.
/-- error: in field d: in (Keyed Code): Code has sort pred (c : (str+ without '^')), which is not a subsort of pred (x : str) -/
#guard_msgs in
#check_schema
  sort C = (str+ without '^')
  predicates
    Code(c : C)
  end
  type Keyed = (P : pred (x : str)) => { [k : str] P(k) : str }
  in { d : (Keyed Code) }

end Examples.Reject
