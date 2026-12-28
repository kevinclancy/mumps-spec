# MUMPS Spec


A vibe-coded, unfinished prototype MUMPS verification system, based on [SchemaTypes](https://github.com/kevinclancy/SchemaTypes/tree/surface-language).

MUMPS globals have no declared schema, so nothing stops a routine from storing a malformed value, or from updating a global and forgetting its index. Here, we write the schema down and prove, in [Lean](https://lean-lang.org), that MUMPS functions preserve it.

For each MUMPS project, we write a schema like this one:
```lean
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
```

It describes which nodes the globals `^appts` and `^byParty` may have, and what may be stored there. (It's an indexed type definition, where the index language consists of logical database predicates and strings.)

Sorts classify string values. For example, `str+` is the sort of non-empty strings. `str+ without '^'` is the set of non-empty strings that do not contain the `^` character. Examining the definition of the `Slot` sort, it is defined as `tuple '^' { clinic : Code, day : Day, time : Num }`, which is the sort of `^`-delimited tuples whose first component, named `clinic` identifies a medical clinic, whose second component `day` stores a day, and whose third component `time` stores the time-of-day of an appointment.

In the `predicates` section, `Appt` is a set of strings conforming to the `Slot` sort, and `Booked` is a binary relation between elements of `Appt` and strings conforming to the `Party` sort. This relation is a partial function due to its functional dependence annotation `s -> p`, meaning that for each slot `s` there is at most one party `p` such that `Booked(s, p)` holds.

The last two lines describe the globals themselves:

- `^appts(s,"party")` stores the party that booked the slot `s`. The subscripts `s` of `^appts` are exactly the slots for which `Appt(s)` holds.
- `^byParty(p,s)` is an index of the same bookings by party. It has a node, with the value `"*"`, for exactly the pairs for which `Booked(s, p)` holds. An appointment without its index entry, or an index entry without its appointment, violates the schema.

With a schema defined, we can define several MUMPS functions and pair them with specifications. This one books a slot if it is free:

```lean
mumps_func book := r#"
BOOK(c,d,t,p)
 NEW s
 SET s=c_"^"_d_"^"_t
 IF '$DATA(^appts(s)) SET ^appts(s,"party")=p SET ^byParty(p,s)="*"
 QUIT
"#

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
```

A specification consists of cases:

- `REQUIRES` gives the conditions under which the case applies. `'` means "not", as in MUMPS.
- `ADDS` lists what becomes true of the predicates. (`REMOVES` lists what stops being true.)
- `PRESERVES` lists the predicates that don't change.
- `ENSURES` gives further conditions that hold after the call.

`mumps_spec` only states the specification. We then prove that the function meets it:

```lean
theorem book_meets : book.Meets Clinic bookSpec := by
  ...
```

This theorem says that if the database conforms to the schema and the arguments have the given sorts, then in each case `BOOK` finishes without an error, changes the predicates as the case says, and leaves a database that still conforms to the schema.
