import SchemaTypes

/-!
# Node types

A *node type* `{ e₁, …, eₙ }` describes one node of a MUMPS tree by its entries:

* a *root* `@ : σ`, the string stored at the node itself, where `σ` is a string type such as `str`
  or `{ x : c | φ }`; or an *optional root* `@? : σ`, which may be absent;
* *fields* `ℓ : τ`, the child at the label `ℓ`; a label that is not an identifier is written as a
  string literal, `"0" : τ`. An *optional field* `ℓ? : τ` or `"0"? : τ` may be absent;
* *key families* `[x : c] φ : τ`, the children at the keys of sort `c` that satisfy the guards,
  total or (with `in`) subset, exactly as in a dictionary.

A dictionary is a node type with one key family, a record one with only fields, and a string type
one with only a root. The kind checker requires the families to be told apart from the labels and
from each other by their key sorts (`Family.Separate`), using the prefix discriminators that unions
of string sorts already use. A key is therefore the key of at most one entry.

`Registry` stores patients under `^patients`, next to a header node `^patients(0)` and an optional
count at `^patients` itself. Each patient node stores the patient's name at the node itself, which
makes the node *populated*, so `PatId` is observable at `^patients(p)` although the patient's
other entries may be empty.
-/

namespace Examples.Nodes

open SchemaTypes SchemaTypes.Surface SchemaTypes.Surface.DSL

schema Registry :=
  -- Patient ids begin with `P-`, so that they are disjoint from the label "0"
  sort PatCode = tuple { tag : "P" : '-', n : str+ }

  predicates
    PatId(p : PatCode)
    Allergy(p : PatCode, a : str+ | PatId(p))
  end

  {
    patients : {
      @? : str,
      "0" : { name : str, created : str },
      [p : PatCode] PatId(p) : {
        @ : str,
        dob : str,
        allergies : { [a : str+] Allergy(p, a) : { @ : str, "severity" : str } }
      }
    }
  }

/-- info: Examples.Nodes.Registry.observable : Registry.observable = true -/
#guard_msgs in
#check Registry.observable

/--
info: {
  patients : {
    @? : str,
    "0" : {
      name : str,
      created : str
    },
    [p : tuple '-' { tag : "P", n : str+ }] PatId(p) : {
      @ : str,
      dob : str,
      allergies : { [a : str+] Allergy(p, a) : {
        @ : str,
        severity : str
      } }
    }
  }
}
-/
#guard_msgs in
#eval IO.println Registry.showNormalForm

theorem loc_patId : Registry.locate 0 = [.field "patients", .comp 0] := by decide
theorem loc_allergy :
    Registry.locate 1 = [.field "patients", .comp 0, .field "allergies", .comp 1] := by decide

section Observe

variable {ρ : Interp} {glo : Instance} (hρ : ρ.Sat Registry.preds)
  (hI : Registry.Conforms ρ glo)

include hρ hI

/-- `PatId(p)` holds exactly when `$DATA(^patients(p))`, for a patient code `p`. The hypothesis on
the sort of `p` is needed: `^patients(0)` holds data, but `0` is not a patient. -/
theorem patId_iff {p : String} (hp : Registry.PatCode.Admits p) :
    ρ.get 0 [p] ↔ glo.Active ["patients", p] := by
  simpa [loc_patId, Obs.Seg.inst] using
    Registry.observe Registry.observable hρ hI (i := 0) rfl (ts := [p])
      (by simpa [PredSig.Dom, PredSig.sorts, Registry.PatCode] using hp)

/-- The node of a patient stores the patient's name at the node itself. -/
theorem name_stored {p : String} (h : ρ.get 0 [p]) : ∃ s, glo ["patients", p] = some s := by
  rw [Registry.conforms_iff Registry.normalize_eq hρ] at hI
  simp only [Registry.normalForm, NTy.Mem.record_iff] at hI
  obtain ⟨-, -, hpat⟩ := hI
  have hnode := hpat _ (List.mem_singleton_self _)
  simp only [NTy.Mem.node_iff] at hnode
  obtain ⟨-, -, -, hfam⟩ := hnode
  have hadm : Registry.PatCode.Admits p := by
    have := ((hρ.get (i := 0) (P := "PatId") rfl).2.1 [p] h).1
    simpa [PredSig.sorts, Registry.PatCode] using this
  have hm := hfam _ (List.mem_singleton_self _) p (by simpa [Registry.PatCode] using hadm) (by simpa using h)
    trivial
  simp only [NTy.Mem.node_iff] at hm
  obtain ⟨hroot, -⟩ := hm
  cases hv : glo ["patients", p] with
  | none => simp [Instance.sub, hv] at hroot
  | some s => exact ⟨s, rfl⟩

end Observe

/-! ## Rejected node types -/

-- The key sort `str` admits the label "0".
/-- error: in { "0" : str, [k : str] : str }: the key sort str of the key family over k admits the label "0", so a key of the node may belong to more than one entry -/
#guard_msgs in
#check_schema { "0" : str, [k : str] : str }

-- Two key families whose key sorts overlap.
/-- error: in { [a : str] : str, [b : "x"] : str }: the key sorts str and "x" of the key families over a and b may admit the same string (the string "x" begins with the prefix ""), so a key of the node may belong to more than one entry -/
#guard_msgs in
#check_schema { [a : str] : str, [b : "x"] : str }

-- Families with disjoint literal prefixes are accepted. The required field makes the node populated.
/-- info: schema of kind ** -/
#guard_msgs in
#check_schema
  { "count" : str, [a : tuple { t : "A" : ':', x : str }] : str, [b : tuple { t : "B" : ':', x : str }] : str }

-- A node type with a required root is populated: its kind is `**`.
/-- info: ** -/
#guard_msgs in
#kind { @ : str, [k : str+] : str }

-- An optional root does not populate the node.
/-- info: * -/
#guard_msgs in
#kind { @? : str, [k : str+] : str }

/-- error: a node type has at most one root -/
#guard_msgs in
#check_schema { @ : str, @? : str }

/-- error: the root of a node type holds a string, so its type must be a string type, such as str or { x : c | φ } -/
#guard_msgs in
#check_schema { @ : { a : str } }

/-- error: a label cannot be the empty string: MUMPS has no empty subscripts -/
#guard_msgs in
#check_schema { "" : str }

/-- error: duplicate field label 'a' -/
#guard_msgs in
#check_schema { a : str, "a" : str }

/-! ## Optional fields

`ℓ? : τ` is the short form of the subset family `[_ : "ℓ"] : τ`, which has at most the key `ℓ`. -/

/-- Optional fields with labels of both forms, beside a family, inside families of both modes, and
as the only entry of a node. -/
schema Notes :=
  predicates Note(n : pos) end
  {
    notes : {
      "0"? : str,
      [n : pos] Note(n) : {
        text : str,
        author? : str+,
        "x-ref"? : { [k : pos] : { page? : num } },
        tags? : { [t : str+] : "" }
      }
    }
  }

-- The printer uses the short form, and does not merge optional fields into families of several keys.
/-- info: predicates Note(n : pos) end { notes : { "0"? : str, [n : pos] Note(n) : { text : str, author? : str+, "x-ref"? : { [k : pos] : { page? : num } }, tags? : { [t : str+] : "" } } } } -/
#guard_msgs in
#eval IO.println (toString Notes)

/--
info: {
  notes : {
    "0"? : str,
    [n : pos] Note(n) : {
      text : str,
      author? : str+,
      "x-ref"? : { [k : pos] : { page? : num } },
      tags? : { [t : str+] : "" }
    }
  }
}
-/
#guard_msgs in
#eval IO.println Notes.showNormalForm

-- The short form means the family that is written out. Only the name of the key differs.
example : (st% { "a"? : str } : Ty) = .dict "_" (.lit "a") .subset [] (.refine "_" .str []) := rfl
example : (st% { [x : "a"] : str } : Ty) = .dict "x" (.lit "a") .subset [] (.refine "_" .str []) :=
  rfl

-- An optional field does not populate a node.
/-- info: * -/
#guard_msgs in
#kind { a? : str }

-- A question mark inside the quotation marks belongs to the label.
/-- info: schema of kind ** -/
#guard_msgs in
#check_schema { "a?" : str, a? : str }

/-- error: duplicate field label 'a' -/
#guard_msgs in
#check_schema { a : str, a? : str }

/-- error: duplicate field label 'a' -/
#guard_msgs in
#check_schema { "a"? : str, a? : str }

/-- error: a label cannot be the empty string: MUMPS has no empty subscripts -/
#guard_msgs in
#check_schema { ""? : str }

-- The messages name the field.
/-- error: in { "1"? : str, [n : pos] : str }: the key sort pos of the key family over n admits the label "1", so a key of the node may belong to more than one entry -/
#guard_msgs in
#check_schema { "1"? : str, [n : pos] : str }

/-- error: in the optional field a: in the dictionary over k: the string sort (str | "x") is not well formed: the alternatives str and "x" of a union may admit the same string (the string "x" begins with the prefix ""), and neither has a character that the other excludes -/
#guard_msgs in
#check_schema { a? : { [k : (str | "x")] : str } }

/-- error: in the optional field a: the value type has kind * -> *, which is not a subkind of * -/
#guard_msgs in
#check_schema { a? : (X :: *) => X }

/-- error: P is not observable: the dictionary at ^a(k) is guarded by P, but it is below the optional field "a", which may be absent -/
#guard_msgs in
schema Hidden :=
  predicates P(k : str+) end
  { a? : { [k : str+] P(k) : str } }

end Examples.Nodes
