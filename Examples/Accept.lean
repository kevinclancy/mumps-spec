import SchemaTypes

/-!
# Schemas that kind check

These are the schemas of `SchemaTypes/Tests/accept` in the F# implementation. Each `schema`
command fails to elaborate unless the schema kind checks, so building this file runs the tests.
-/

namespace Examples.Accept

open SchemaTypes.Surface SchemaTypes.Surface.DSL

/-- Applying `T` to `y` must not let `T`'s bound `y` capture the argument. -/
schema (unobservable) captureAvoidance :=
  predicates
    P(a : str, b : str)
  end
  type T = (x : str) => { [y : str] P(x, y) : { z : { y : str | P(x, y) } } }
  in { d : { [y : str] : (T y) } }

/-- A type function whose parameter is itself an index-to-type function with a proof parameter.
-/
schema higherKinded :=
  predicates
    Q(a : str)
  end
  type Apply = (F :: (x : str) -> (pf : prf Q(x)) -> *) => { [k : str] Q(k) : (F k) }
  type Leaf = (c : str) => prf Q(c) => { self : { s : str | Q(s) }, name : str }
  in { d : (Apply !Leaf) }

/-- A type function that takes a string and a proof about it. -/
schema indexAbstraction :=
  predicates
    Kind(k : str)
    Tagged(k : str, x : str | Kind(k))
  end
  type Ref = (k : str) => prf Kind(k) => { x : str | Tagged(k, x) }
  in {
    kinds : { [k : str] Kind(k) : { [x : str] Tagged(k, x) : "*" } },
    favorites : { [k : str] Kind(k) : { best : (Ref k) } }
  }

/-- A string literal as a predicate argument. -/
schema literalArgument :=
  predicates
    P(k : str, x : str)
  end
  in {
    tagged : { [k, x : str] P(k, x) : "*" },
    best : { z : str | P("gold", z) }
  }

/-- A dictionary with two guards, which together supply the proofs that `R` requires. -/
schema (unobservable) multipleGuards :=
  predicates
    P(a : str)
    Q(a : str)
    R(a : str | P(a), Q(a))
  end
  in {
    ps : { [x : str] P(x) : "*" },
    qs : { [x : str] Q(x) : "*" },
    d : { [x : str] P(x), Q(x) : { [y : str] R(x) : { p : { z : str | P(z) } } } }
  }

/-- A predicate with no string arguments. -/
schema (unobservable) nullaryPredicate :=
  predicates
    Flag()
  end
  in { d : { [k : str] Flag() : str } }

/-- A predicate passed as the argument of an index-to-type function. -/
schema predicateArgument :=
  predicates
    Q(a : str)
  end
  type Keyed = (P : pred (x : str)) => { [k : str] P(k) : { other : { o : str | P(o) } } }
  in { d : (Keyed Q) }

/-- A predicate parameter may have the name of a declared predicate, which it shadows. The printer
renames the parameter, since `P` already names the declared predicate. -/
schema shadowedPredicate :=
  predicates
    P(a : str)
  end
  type Keyed = (P : pred (x : str)) => { [k : str] P(k) : { other : { o : str | P(o) } } }
  in { d : (Keyed P) }

/--
info: predicates P(a : str) end type Keyed = (P' : pred (x : str)) => { [k : str] P'(k) : { other : { o : str | P'(o) } } } in { d : (Keyed P) }
-/
#guard_msgs in
#eval IO.println (toString shadowedPredicate)

/-- Type-to-type functions applied with `!`. -/
schema typeApplication :=
  predicates
    Q(a : str)
  end
  type Keyed = (V :: *) => { [k : str] Q(k) : V }
  in { d : (Keyed !{ name : str }), e : (Keyed !{ o : str | Q(o) }) }

/-! The following two schemas are rejected by the F# implementation's code generator, because
no dictionary can serve as a decision procedure for their refinements. They are well kinded, and
code generation is out of scope here. -/

/-- No dictionary is keyed by `P`, so a tester could not decide `P(z)`. -/
schema (unobservable) noDecisionProcedure :=
  predicates
    P(a : str)
  end
  in { d : { p : { z : str | P(z) } } }

/-- The only dictionary keyed by `R` has a key that no proof constrains. -/
schema (unobservable) unconstrainedKey :=
  predicates
    Q(a : str)
    R(a : str)
  end
  in {
    d : { [c : str] Q(c) : { [x : str] Q(c) : { [y : str] R(y) : "*" } } },
    e : { [c : str] Q(c) : { r : { z : str | R(z) } } }
  }

/-! ## Kinds of type operators -/

/-- info: (Q : pred (a : str)) -> (x : str) -> prf Q(x) -> ** -/
#guard_msgs in
#kind (Q : pred (a : str)) => (x : str) => prf Q(x) => { s : { y : str | Q(y) } }

/-- info: (* -> *) -> * -/
#guard_msgs in
#kind (F :: * -> *) => (F !str)

/-- info: (P : pred (x : str)) -> * -/
#guard_msgs in
#kind (P : pred (x : str)) => { [k : str] P(k) : str }

/-- A predicate that requires fewer string sorts may be passed where a predicate on literals is
expected (`Q-Pred` is contravariant in the string sorts). -/
schema (unobservable) predicateSubsort :=
  predicates
    Q(a : str)
  end
  type Keyed = (P : pred (x : "a")) => { [k : "a"] P(k) : str }
  in { d : (Keyed Q) }

/-- The sorts of a predicate parameter are its *domain*: `Keyed` applies `P` only to `"a"`, so `Q`
may hold of other strings too. The database with an empty dictionary `d` conforms when `Q` holds
of `"b"` alone. (Before the domain reading, a predicate passed for `P` had to hold of `"a"` only,
and this theorem was false.) -/
theorem predicateSubsort_wider :
    predicateSubsort.Conforms [(· = ["b"])] SchemaTypes.Instance.empty := by
  rw [predicateSubsort.conforms_iff predicateSubsort.normalize_eq
    (by simp [Interp.Sat, predicateSubsort, PredSig.sorts])]
  simp [predicateSubsort.normalForm]

/-- Populated types (`**`) may be passed where proper types (`*`) are expected. -/
schema populatedSubkind :=
  type Wrap = (V :: *) => { v : V }
  in { d : (Wrap !str) }

/-- `in` makes a subset dictionary: its keys may be any of the strings that satisfy the guards. In `allCards`, the second guard needs the proof that the
first one supplies. -/
schema (unobservable) subsetGuards :=
  predicates
    CustId(c : str)
    CardId(c : str, k : str | CustId(c))
  end
  in {
    customers : { [c : str] CustId(c) : { cards : { [k : str] in CardId(c, k) : "*" } } },
    allCards : { [c, k : str] in CustId(c), CardId(c, k) : "*" }
  }

/-! ## Beyond the F# tests -/

/-- `str+` is the sort of the nonempty strings. A nonempty literal is a nonempty string, so
`Code("A")` kind checks, and `str+` is also a type. -/
schema nonemptyStrings :=
  predicates
    Code(c : str+)
    Alias(a : str+, c : str+ | Code(c))
  end
  in {
    codes : { [c : str+] Code(c) : { label : str+, note : str } },
    aliases : { [a : str+, c : str+] Code(c), Alias(a, c) : "*" },
    fallback : { x : "A" | Code(x) }
  }

/-- The requirement `Region(r)` justifies the outer guard on the path to `Store`'s location
(compare `Reject.unjustifiedGuard`). -/
schema regions :=
  predicates
    Region(r : str)
    Store(r : str, s : str | Region(r))
  end
  in { regions : { [r : str] Region(r) : { name : str, stores : { [s : str] Store(r, s) : "*" } } } }

/--
info: Region at ^regions(r)
Store at ^regions(r,"stores",s)
-/
#guard_msgs in
#eval (List.range 2).forM fun i => IO.println (regions.showLocation i)

/-- `Owns(k, c)` lists the card before the customer, but the customer is the outer key: the location
uses component 1 of the tuple first. -/
schema permutedKeys :=
  predicates
    Cust(c : str)
    Owns(k : str, c : str | Cust(c))
  end
  in { customers : { [c : str] Cust(c) : { name : str, cards : { [k : str] Owns(k, c) : "*" } } } }

/-- info: Owns at ^customers(c,"cards",k) -/
#guard_msgs in
#eval IO.println (permutedKeys.showLocation 1)

/--
info: [SchemaTypes.Surface.Obs.Seg.field "customers",
 SchemaTypes.Surface.Obs.Seg.comp 1,
 SchemaTypes.Surface.Obs.Seg.field "cards",
 SchemaTypes.Surface.Obs.Seg.comp 0]
-/
#guard_msgs in
#eval permutedKeys.locate 1

/-- The first dictionary guarded by `Code` is a subset dictionary, which cannot be its location; the
search moves on to the second. -/
schema secondCandidate :=
  predicates Code(c : str) end
  in {
    favourites : { [c : str] in Code(c) : "*" },
    codes : { [c : str] Code(c) : "*" }
  }

/-- info: Code at ^codes(c) -/
#guard_msgs in
#eval IO.println (secondCandidate.showLocation 0)

/-! ## Functional dependencies -/

/-- Keys relative to an enclosing dictionary, as in XML Schema. A card number is unique within a
customer, so the customer and the number determine the card; and `Email` is one-to-one. -/
schema relativeKeys :=
  predicates
    Cust(c : str)
    Card(c : str, n : str, id : str | Cust(c)) where c, n -> id
    Email(c : str, e : str | Cust(c)) where c -> e; e -> c
  end
  in {
    customers : { [c : str] Cust(c) : {
      name : str,
      cards : { [n, id : str] Card(c, n, id) : "*" },
      email : { [e : str] Email(c, e) : "*" }
    } }
  }

/--
info: predicates Cust(c : str) Card(c : str, n : str, id : str | Cust(c)) where c, n -> id Email(c : str, e : str | Cust(c)) where c -> e; e -> c end { customers : { [c : str] Cust(c) : { name : str, cards : { [n : str, id : str] Card(c, n, id) : "*" }, email : { [e : str] Email(c, e) : "*" } } } }
-/
#guard_msgs in
#eval IO.println (toString relativeKeys)

/-- `Q-Pred` accepts a predicate whose dependencies *derive* the expected ones: `a -> b` and
`b -> c` give `a -> c` (compare `Reject`, where they do not). -/
schema derivedDependency :=
  predicates
    Link(a : str, b : str, c : str) where a -> b; b -> c
  end
  type Index = (P : pred (x : str, y : str, z : str) where x -> z) =>
    { [x, y, z : str] P(x, y, z) : "*" }
  in { links : (Index Link) }

/-- info: (P : pred (x : str, y : str) where x -> y) -> * -/
#guard_msgs in
#kind (P : pred (x : str, y : str) where x -> y) => { [k, v : str] P(k, v) : "*" }

-- Derivation by attribute closure: transitivity, augmentation, and a composite left-hand side.
example : FunDep.derives [⟨[0], [1]⟩, ⟨[1], [2]⟩] ⟨[0], [2]⟩ = true := by decide
example : FunDep.derives [⟨[0], [1]⟩] ⟨[0, 2], [1, 2]⟩ = true := by decide
example : FunDep.derives [⟨[0, 1], [2]⟩, ⟨[2], [3]⟩] ⟨[1, 0], [3]⟩ = true := by decide
example : FunDep.derives [⟨[0], [1]⟩] ⟨[1], [0]⟩ = false := by decide
example : FunDep.derives [⟨[0, 1], [2]⟩] ⟨[0], [2]⟩ = false := by decide

/-- A declared predicate with a dependency: two of its tuples that agree on the left-hand side agree
on the right-hand side (`Interp.Sat.funDep`). Here the dependency `a -> c` is derived. -/
theorem link_derived {ρ : Interp} (hρ : ρ.Sat derivedDependency.preds) {a b c b' c' : String}
    (h₁ : ρ.get 0 [a, b, c]) (h₂ : ρ.get 0 [a, b', c']) : c = c' := by
  have hb : b = b' := by
    simpa using hρ.funDep (i := 0) rfl (fd := ⟨[0], [1]⟩) (by decide) h₁ h₂ (by simp)
  subst hb
  simpa using hρ.funDep (i := 0) rfl (fd := ⟨[1], [2]⟩) (by decide) h₁ h₂ (by simp)

/-! ## Tuple, union and `without` sorts -/

/-- A tuple with a delimiter after each field, a union with a single alternative (written with a
leading bar), and a tuple nested in the last field of another, which may contain any character. -/
schema packedSorts :=
  sort Word = (str without '|', ';')
  sort Pair = tuple { a : Word : '|', b : Word : ';', c : tuple '|' { d : Word, e : str } }
  sort One = (| "x")
  predicates
    Packed(p : Pair, o : One)
  end
  { packed : { [p : Pair, o : One] Packed(p, o) : "*" } }

/-- info: Packed(p : tuple { a : (str without '|', ';') : '|', b : (str without '|', ';') : ';', c : tuple '|' { d : (str without '|', ';'), e : str } }, o : (| "x")) -/
#guard_msgs in
#eval IO.println (Pretty.ppSig ["Packed"] [] (packedSorts.preds.getD 0 default).2 |> ("Packed" ++ ·))

/-- Sorts in an index abstraction, a refinement and a signature. A predicate whose formal has sort
`str` may be passed where one over a smaller sort is expected (`Q-Pred` is contravariant). -/
schema sortedOperator :=
  sort Code = (str+ without '^')
  sort Key = tuple '^' { a : Code, b : Code }
  predicates
    Known(k : str)
  end
  type Index = (P : pred (k : Key)) => { [k : Key] P(k) : { tag : { t : Code | true } } }
  in { known : { [k : str] Known(k) : "*" }, index : (Index Known) }

/-- info: (P : pred (k : tuple '^' { a : (str+ without '^'), b : (str+ without '^') })) -> * -/
#guard_msgs in
#kind (P : pred (k : tuple '^' { a : (str+ without '^'), b : (str+ without '^') })) =>
  { [k : tuple '^' { a : (str+ without '^'), b : (str+ without '^') }] P(k) : "*" }

-- Prefix discrimination looks past literal fields and their delimiters: `"A"` and `A:…` are
-- disjoint, and so are two literals of which one is a prefix of the other.
/-- info: schema of kind * -/
#guard_msgs in
#check_schema sort U = ("A" | "AB" | tuple ':' { t : "A", x : str }) { [k : U] : str }

-- Subsorting between the new sorts, decided by the kernel.
example : StrSort.union [.lit "a", .lit "b"] ≤ .union [.lit "b", .lit "c", .lit "a"] := by decide
example : StrSort.tuple "x" (.lit "a") [('|', false, "y", .strPlus)] ≤
    .tuple "u" .str [('|', false, "v", .str)] := by decide
example : ¬ StrSort.tuple "x" (.lit "a") [('|', false, "y", .strPlus)] ≤
    .tuple "u" .str [(';', false, "v", .str)] := by decide
example : StrSort.without (.without .str ['a']) ['b'] ≤ .without .str ['b', 'a'] := by decide
example : (StrSort.union []).le (.lit "nothing") = true := by decide
-- Equality of sorts is decided by the kernel as well.
example : StrSort.tuple "x" .str [('|', false, "y", .union [.lit "a"])] ≠
    .tuple "x" .str [('|', false, "y", .union [.lit "b"])] := by decide

/-! ## Keywords that are not reserved

The words of the surface language are not keywords of Lean (`doc`, section "Keywords that are not
reserved"), so a file that imports the library may use them as identifiers. -/

namespace Keywords
def str := 1
def pred := 2
def prf := 3
def predicates := 4
def type := 5
def tuple := 6
def without := 7
def sort := 8
def num := 9
def pos := 10
def tagged := 11
example : str + pred + prf + predicates + type + tuple + without + sort + num + pos + tagged =
  66 := rfl
end Keywords

end Examples.Accept
