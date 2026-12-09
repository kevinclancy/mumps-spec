# SchemaTypes in Lean

A Lean 4 embedding of the surface language of
[SchemaTypes](https://github.com/kevinclancy/SchemaTypes/tree/surface-language), with a kind
checker that is proven sound and complete with respect to the kinding rules of
`doc/surface-and-core.tex`.

The goal is to support a later embedding of MUMPS, in which we prove that MUMPS code preserves
schemas. This project covers only the schema language. It does not generate testers or validation
code.

Building requires Lean `v4.36.0` (see `lean-toolchain`) and no other dependencies.

```
lake build        # builds the library and runs the examples and tests in Examples/
```

## Writing schemas

Schemas are written in the concrete syntax of the F# implementation:

```lean
import SchemaTypes
open SchemaTypes.Surface SchemaTypes.Surface.DSL

schema ECommerce :=
  predicates
    CustId(cust : str)
    CardType(cardType : str)
    CardId(cust : str, card : str | CustId(cust))
  end
  type Card = { billingAddr : str, cardType : { x : str | CardType(x) } }
  type Customer = (cust : str) => prf CustId(cust) => {
    name : str,
    card : { [card : str] CardId(cust, card) : Card }
  }
  in
  {
    cardTypes : { [x : str] CardType(x) : "*" },
    customers : { [x : str] CustId(x) : (Customer x) }
  }
```

A schema is a `predicates` block followed by a type, its body. The predicates are the parameters
of the schema: a schema denotes a set of database instances once they are interpreted. The block
is not a type, and it may only appear at the start of a schema.

The `schema` command resolves names, expands the derived forms, and runs the checker. If the
predicate declarations are well formed, the body is well kinded in their scope, the body has a
normal form (see below), and every predicate is observable (see below), it defines

* `ECommerce : Schema`, the abstract syntax, with fields `preds` and `body`;
* `ECommerce.hasKind : HasKind ECommerce.preds [] [] ECommerce.body κ`;
* `ECommerce.isSchema : IsSchema ECommerce`;
* `ECommerce.normalForm : NTy` and `ECommerce.normalize_eq : ECommerce.normalize = some ECommerce.normalForm`;
* `ECommerce.observable : ECommerce.observable = true`.

The kernel checks the theorems by evaluating the verified checkers, so they do not depend on the
elaborator.

### Observability

Every predicate must be stored somewhere, so that a program can test it. A predicate is
*observable* if, in every conforming database, it holds of a tuple exactly when the database has
data at a location that the tuple determines. In the schema above, `CardId(c,k)` holds exactly when
`$DATA(^customers(c,"card",k))`, and `CustId(c)` exactly when `$DATA(^customers(c))`. The latter
needs the field `name`: without it, a customer with no cards would store nothing. The theorem
`Schema.observe` (in `SchemaTypes/Semantics/Observable.lean`) states this for every observable
schema, and `Schema.observe_nonempty` adds that the components of such a tuple are nonempty
strings, since they are subscripts. A schema that fails the check is rejected with the reason:

```
CustId is not observable: the values of the dictionary at ^customers(cust) are not populated, so
an entry may store nothing
```

`schema (unobservable) N := …` skips the check. `#check_schema` never performs it.

### Normal forms

The body of a schema evaluates to a first-order tree of dictionaries, records and refinements, its
*normal form* (`NTy`, in `SchemaTypes/Semantics/Normal.lean`). Type definitions, operators and
predicate parameters are gone, and each guard is a declared predicate applied to dictionary keys.
`Schema.conforms_iff` states that a database conforms to a schema exactly when it belongs to its
normal form, so proofs can unfold the normal form instead of the schema. The observability check
runs on the normal form, and its messages name the type definition in which a dictionary was
written. `ECommerce.showNormalForm` prints the normal form in the concrete syntax.

### Functional dependencies

A predicate signature may end with functional dependencies among its formals, with Haskell's
notation:

```lean
schema Orders :=
  predicates
    OrderId(o : str)
    OrderCust(o : str, c : str | OrderId(o)) where o -> c
  end
  in {
    orders : { [o : str] OrderId(o) : { cust : { c : str | OrderCust(o, c) } } },
    ordersByCust : { [c, o : str] OrderId(o), OrderCust(o, c) : "*" }
  }
```

`where o -> c` says that two tuples of `OrderCust` that agree on `o` agree on `c`: an order has at
most one customer. Each side is a comma-separated list of formals, and several dependencies are
separated by `;`, as in `where c -> e; e -> c`. A dependency whose left-hand side includes the keys
of an enclosing dictionary acts as a key relative to that dictionary, as in XML Schema
(`Card(c : str, n : str, id : str) where c, n -> id`). Dependencies are upper bounds only. They
constrain the interpretations of the predicates (`PredSig.Respects`), and
`Interp.Sat.funDep` gives them to proofs.

A predicate may be passed for a predicate parameter if its dependencies derive the parameter's
(`a -> b` and `b -> c` derive `a -> c`). Derivation is decided by attribute closure
(`SchemaTypes/Surface/FunDep.lean`), which is proven sound and proven to compute the least closed
set, so subsorting stays a preorder.

`Examples/OrderIndex.lean` uses the dependency above to keep a secondary index honest:

* an index entry `^ordersByCust(c,o)` means that the customer of `o` is `c` (`index_sound`);
* a database whose index lists one order under two customers conforms to the schema without the
  dependency but not with it;
* the function `REASSIGN(o,d,c)`, which kills the old index entry and sets the new one, meets its
  specification (`reassign_meets`);
* no function meets a specification that `ADDS OrderCust(o,c)` without `REMOVES OrderCust(o,d)`
  (`forgetful_unmeetable`).

Other commands:

| Command | Effect |
|---|---|
| `#check_schema S` | checks that `S` is a schema and prints the kind of its body |
| `#kind τ` | prints the kind of a closed type (which need not be a schema) |
| `st% τ` | a term of type `Ty`, without kind checking |
| `toString S` | prints a `Schema` (or a `Ty`) in the concrete syntax |

Scope errors, such as an unbound variable, are reported at the identifier. Kind errors are
reported on the whole type, and the message describes where the error is:

```
in field cards: in the dictionary over c: in the dictionary over k: CardId(c, k) requires a proof
of CustId(c), which is not in the context (the context contains no proofs)
```

### Differences from the `.st` syntax

* Comments are `--`, not `//`.
* Kinds can be parenthesized, as in `(* -> *) -> *`, and can have anonymous index parameters,
  as in `prf φ -> κ`. The latter mirrors the anonymous abstraction `q => τ` of types.
* A proof variable cannot be passed explicitly as an index argument (see below).
* A `predicates` block may only begin a schema. The F# implementation also allows it inside a
  type, where it means a union over the predicates. There are no unions here. To range a
  dictionary over some of the strings that satisfy its guards, write the subset dictionary
  `{ [k : str] in φ : τ }` instead.
* The string sort `str+` admits the nonempty strings, the strings that can be MUMPS subscripts.
  It is also a type. A nonempty literal is a subsort of `str+`, and `str+` is a subsort of `str`.
* A signature may end with functional dependencies, `where x, y -> z; …` (see above).
* `schema` is a keyword only after `open SchemaTypes.Surface.DSL`, so other files can still use
  `schema` as an identifier. The other keywords (`str`, `pred`, `prf`, `true`, `predicates`,
  `type`) are never reserved in ordinary Lean code.

## Layout

| Module | Contents |
|---|---|
| `SchemaTypes/Surface/Syntax.lean` | abstract syntax, substitution |
| `SchemaTypes/Surface/FunDep.lean` | functional dependencies: attribute closure, its fixed point, derivation is a preorder |
| `SchemaTypes/Surface/Context.lean` | predicate, sort and kind contexts, lookup, entailment |
| `SchemaTypes/Surface/Judgments.lean` | the declarative rules, as inductive propositions |
| `SchemaTypes/Surface/Check.lean` | the executable kind checker |
| `SchemaTypes/Surface/Correctness.lean` | the checker decides the judgments |
| `SchemaTypes/Surface/Metatheory.lean` | subsorting and subkinding are preorders |
| `SchemaTypes/Surface/Pretty.lean` | printing in the concrete syntax |
| `SchemaTypes/Surface/DSL/` | concrete syntax and elaboration |
| `SchemaTypes/Semantics/Instance.lean` | database instances, `SET`, `KILL` |
| `SchemaTypes/Semantics/Types.lean` | semantics of types and schemas over instances |
| `SchemaTypes/Semantics/Normal.lean` | normal forms of schemas, the normalizer, and its correctness (`Schema.conforms_iff`) |
| `SchemaTypes/Semantics/Observable.lean` | the observability check, its soundness (`Schema.observe`), and its error messages |
| `SchemaTypes/MUMPS/Basic.lean` | a MUMPS fragment and its semantics |
| `SchemaTypes/MUMPS/Spec.lean` | functions, specifications (parameter sorts, and cases with `REQUIRES`/`ADDS`/`REMOVES`/`PRESERVES`/`ENSURES`), what it means to meet one |
| `SchemaTypes/MUMPS/Parse.lean` | parsing functions and specifications from MUMPS notation |
| `SchemaTypes/MUMPS/Elab.lean` | the commands `mumps_func` and `mumps_spec` |
| `SchemaTypes/MUMPS/Print.lean` | printing functions as MUMPS code and specifications in MUMPS-like notation |
| `Examples/` | the e-commerce schema, the F# accept/reject tests, round-trip tests, the function `ADDCARD` with a two-case specification and its proof (`AddCard.lean`), and a secondary index kept consistent by a functional dependency, with the function `REASSIGN` and its proof (`OrderIndex.lean`) |

Constructors of the judgments are named after the rules of the paper: `HasKind.iapp` is
`K-IndApp`, `Kind.Le.forget` is `SK-Forget`, and so on.

The main theorem is

```lean
theorem kindOf_ok_iff : kindOf Ω Γ τ = .ok κ ↔ HasKind Ω Γ τ κ
```

so the checker returns exactly the derivable kinds. Its corollaries are uniqueness of kinds
(`HasKind.unique`) and decidability of every judgment.

## Design

This formalization differs from the earlier one in `SchemaTypesLean/` in the following ways.

**Variables.** Index and type variables are de Bruijn indices, and each binder keeps the name the
author wrote as a hint, as Lean's own `Expr` does. No judgment looks at name hints. They are used
only for printing.

Terms are not indexed by the number of variables in scope (no `Fin n`), so the rules need no
casts.

**Proofs are hypotheses, not variables.** Proofs are irrelevant, and a well-sorted formula never
mentions a proof variable. So a sort context is a single list of entries, each either
`var x q` (an index variable, which occupies a de Bruijn slot) or `hyp φ` (a hypothesis, which does
not). Proof parameters become non-binding formers:

* the kind `(b : prf φ) -> κ` is `Kind.imp φ κ`;
* the type `(b : prf φ) => τ` is `Ty.plam φ τ`.

This keeps the scoping simple:

* The guards of a dictionary and its value type are under exactly one binder, the key.
* The proof section of a predicate signature is under exactly its string formals.
* Adding a hypothesis never requires shifting.

Entailment `Ω ⊩ φ` is membership of `φ` in the hypotheses of `Ω`. Rule `Q-Prf` is replaced by
`SK-Imp`, which requires the two formulas to be identical, and `K-IndAbs` has a counterpart
`K-PrfAbs` for `Ty.plam`.

The only surface programs this excludes are those that pass a named proof variable as an index
argument. Such programs are never needed, because `K-IndApp` discharges proof parameters
automatically.

**Context formation.** `WfCtx Ω` is an ordinary inductive over one list. Each entry is checked
against the entries after it, and the judgment is not parameterized by a second context.

**Signatures.** In `PredSig`, the first string formal is variable `0` inside the proof section,
so the requirement `P(a, b)` of a signature `(a : str, b : str | …)` is `P(#0, #1)`. Instantiating
the formals with arguments is `Subst.ofList`.

**Judgments and checker.** The rules are inductive propositions. The checker is a separate,
structurally recursive function, so the kernel can evaluate it. This is what makes the
`schema` command's proofs possible.

### Deviations from the paper's rules

* `K-Record` requires a record to be nonempty and its labels to be distinct. The paper states
  both as syntactic invariants, and the F# implementation checks neither.
* A schema's body must have a subkind of `*` (`IsSchema`). The paper requires this; the F#
  implementation does not check it.
* The string sort `str+` and its subsorting rules (`C-StrPlus`, `C-LitPlus`) are additions.
* Functional dependencies are additions: `S-Pred` checks that they are well formed, and `Q-Pred`
  requires the dependencies of the predicate passed to derive those of the sort expected.
* In the semantics, no key present in a dictionary is the empty string.
* The `schema` command requires every predicate to be observable.

## Writing MUMPS functions and specifications

After `open SchemaTypes.MUMPS`, functions and their specifications are written in MUMPS notation,
as raw string literals so that MUMPS quotes need no escapes:

```lean
mumps_func addCard := r#"
ADDCARD(c,k,a,t)
 IF $DATA(^customers(c)),'$DATA(^customers(c,"card",k)),$DATA(^cardTypes(t)) SET ^customers(c,"card",k,"billingAddr")=a SET ^customers(c,"card",k,"cardType")=t
 QUIT
"#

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
```

`mumps_func` defines `addCard : Func`. `mumps_spec` checks the header against `addCard`, resolves
the schema named after `FOR`, runs `Spec.check`, and defines `addCardSpec : FuncSpec`, a constant
for each case (`addCardSpec.present`, `addCardSpec.added`), and the theorem
`addCardSpec.wellFormed`. Errors are reported at their position in the text. The theorem to prove
is then `addCard.Meets ECommerce addCardSpec`.

## Next steps

A first prototype of the MUMPS side exists: a semantics of schemas over database instances, a
loop-free fragment of MUMPS, specifications of functions in MUMPS-like notation, parsers for
functions and specifications (see below), `Examples/AddCard.lean`, which proves that the function `ADDCARD` meets its two-case
specification relative to the e-commerce schema, and `Examples/OrderIndex.lean`, which proves that
`REASSIGN` maintains a secondary index. `doc/sections/mumps.tex` describes it. Natural
next steps:

* **Lemmas about the semantics**, such as locality and the effect of adding a tuple to a predicate,
  so that preservation proofs do not unfold the whole schema.
* **Loops** (`FOR` over `$ORDER`), and specifications of subroutines.
* **Routine files**: reading functions and specifications from `.m` files, with comments and
  several labels per routine.
* **More specification forms**, such as values before the call (`OLD`) and frames (`MODIFIES`).
* **Metatheory of kinding**: substitution, weakening, regularity, and a semantics of kinds.
* **Precise positions for kind errors.**
