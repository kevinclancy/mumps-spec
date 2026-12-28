# MUMPS Spec


A vibe-coded, unfinished prototype MUMPS verification system, based on [SchemaTypes](https://github.com/kevinclancy/SchemaTypes/tree/surface-language).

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

It's an indexed type definition, where the index language consists of logical database predicates.

Then, we can define several MUMPS functions and pair them with specifications:

```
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
 CASE taken
  REQUIRES Appt(c_"^"_d_"^"_t)
  PRESERVES Appt,Booked
"#
```

To read a schema in a web browser, with the comment of each name in a pop-up, run

```
lake exe schemahtml Examples/DataDictionary.lean -o FileManDD.html
```

A comment belongs to the definition or field on the line below it.
