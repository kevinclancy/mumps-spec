import SchemaTypes

/-!
# Packed keys: tuple and union sorts

MUMPS programs often pack several strings into one subscript, separated by a delimiter, and read
them back with `$PIECE`. They also tell identifiers of different kinds apart by a prefix. Tuple
sorts and union sorts, which come from the SchemaTypes2 implementation, describe such subscripts.

The schema below records visits to clinics. A visit is packed as `clinic^yyyy-mm-dd`, and the
party seen is a patient `P:id`, a member of staff `S:id`, or `anon`. Clinic codes and ids may not
contain `^` or `:`, so that the delimiters split the keys unambiguously.
-/

namespace Examples.PackedKeys

open SchemaTypes.Surface SchemaTypes.Surface.DSL

/-- Visits to clinics, keyed by packed strings. -/
schema Visits :=
  sort Code = (str+ without '^', ':')
  sort Part = (str+ without '-')
  sort Day = tuple '-' { y : Part, m : Part, d : Part }
  sort Visit = tuple '^' { clinic : Code, day : Day }
  sort Patient = tuple ':' { kind : "P", id : Code }
  sort Staff = tuple ':' { kind : "S", id : Code }
  sort Party = | Patient | Staff | "anon"
  predicates
    Clinic(c : Code)
    Saw(v : Visit, p : Party)
  end
  { clinics : { [c : Code] Clinic(c) : { name : str } },
    visits : { [v : Visit, p : Party] Saw(v, p) : "*" } }

/-! ## The sorts

`schema` defines a constant for each sort, `Visits.Visit` and so on, with a proof that it is well
formed, `Visits.Visit.wf`. -/

/--
info: predicates Clinic(c : (str+ without '^', ':')) Saw(v : tuple '^' { clinic : (str+ without '^', ':'), day : tuple '-' { y : (str+ without '-'), m : (str+ without '-'), d : (str+ without '-') } }, p : (tuple ':' { kind : "P", id : (str+ without '^', ':') } | tuple ':' { kind : "S", id : (str+ without '^', ':') } | "anon")) end { clinics : { [c : (str+ without '^', ':')] Clinic(c) : { name : str } }, visits : { [v : tuple '^' { clinic : (str+ without '^', ':'), day : tuple '-' { y : (str+ without '-'), m : (str+ without '-'), d : (str+ without '-') } }, p : (tuple ':' { kind : "P", id : (str+ without '^', ':') } | tuple ':' { kind : "S", id : (str+ without '^', ':') } | "anon")] Saw(v, p) : "*" } }
-/
#guard_msgs in
#eval IO.println (toString Visits)

-- Every sort is a subsort of `str`; these are also subsorts of `str+`.
example : Visits.Visit ≤ .strPlus := by decide
example : Visits.Party ≤ .strPlus := by decide
-- An alternative is a subsort of its union, and so is a literal that one of them admits.
example : Visits.Patient ≤ Visits.Party := by decide
example : StrSort.lit "anon" ≤ Visits.Party := by decide
-- A clinic code cannot contain `^`, so it is not a visit, which always does.
example : ¬ Visits.Code ≤ Visits.Visit := by decide
-- Excluding characters makes a sort smaller.
example : Visits.Code ≤ (StrSort.without .str ['^']) := by decide
example : ¬ (StrSort.without .str ['^']) ≤ Visits.Code := by decide

/-! ## Tuples split at their delimiters

The clinic of a visit is everything before the first `^`, which is what `$PIECE(v,"^",1)` computes,
and the day is everything after it. Both have the sorts that the tuple gives them. -/

theorem visit_pieces {v : List Char} (h : Visits.Visit.Matches v) :
    Visits.Code.Matches (v.takeWhile (· != '^')) ∧
      Visits.Day.Matches (v.dropWhile (· != '^')).tail :=
  -- the rest of the tuple is a tuple with one field, the day
  have h := Visits.Visit.wf.tuple_piece h
  ⟨h.1, StrSort.matches_tuple_nil.mp h.2⟩

/-- So a visit determines its clinic and its day. -/
theorem visit_unique {c c' d d' : List Char} (hc : Visits.Code.Matches c)
    (hc' : Visits.Code.Matches c') (h : c ++ '^' :: d = c' ++ '^' :: d') : c = c' ∧ d = d' :=
  Visits.Visit.wf.tuple_split_unique hc hc' h

/-! ## Unions are discriminated by prefixes

No string is both a patient and a member of staff, because their prefixes `P:` and `S:` differ;
nor is `anon` either of them. -/

theorem patient_not_staff {l : List Char} (h₁ : Visits.Patient.Matches l)
    (h₂ : Visits.Staff.Matches l) : False := by
  have := Visits.Party.wf.union_disjoint
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at this
  exact this.1.1 l h₁ h₂

theorem anon_not_patient {l : List Char} (h₁ : Visits.Patient.Matches l)
    (h₂ : (StrSort.lit "anon").Matches l) : False := by
  have := Visits.Party.wf.union_disjoint
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at this
  exact this.1.2 l h₁ h₂

end Examples.PackedKeys
