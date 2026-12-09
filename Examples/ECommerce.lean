import SchemaTypes

/-!
# The e-commerce schema

The example schema from the SchemaTypes README (`SchemaTypes/ECommerce.st` in the F#
implementation), written in Lean, with three changes.

* `purchases` uses the `in` form, which the F# implementation does not have: a customer's purchases
  are some of the purchase ids, not all of them.
* `Customer` has a `name` field. Without it, a customer with no purchases and no cards stores
  nothing, so `CustId` could not be read off the database.
* The top-level dictionary `purchaseIds` stores every purchase id. Before, the purchase ids were
  stored only under the customers that made them, so `PurchaseId` could not be read off the
  database either: `$DATA(^customers(x,"purchases",p))` depends on `x`.

The `schema` command checks that every predicate is *observable*: it is the set of tuples at which
some fixed location of the database holds data. The last two changes make the schema observable.
The schema does not say that a purchase belongs to at most one customer. A predicate
`Owns(c, p) where p -> c` guarding the purchases of each customer could say it, as `OrderCust` does
for orders in `Examples/OrderIndex.lean`.
-/

namespace Examples

open SchemaTypes.Surface SchemaTypes.Surface.DSL

/-- Items, customers, their purchases, and their cards. -/
schema ECommerce :=
  predicates
    ItemId(item : str)
    CustId(cust : str)
    PurchaseId(purchase : str)
    CardType(cardType : str)
    CardId(cust : str, card : str | CustId(cust))
  end

  type Card = {
    billingAddr : str,
    cardType : { x : str | CardType(x) }
  }

  type Purchase = (cust : str) => prf CustId(cust) => {
    itemId : { x : str | ItemId(x) },
    cardId : { x : str | CardId(cust, x) }
  }

  type Customer = (cust : str) => prf CustId(cust) => {
    name : str,
    purchases : {
      -- `in`: this customer's purchases are some of the purchase ids, not all of them
      [p : str] in PurchaseId(p) : (Purchase cust)
    },
    card : {
      [card : str] CardId(cust, card) : Card
    }
  }

  in

  {
    items : { [x : str] ItemId(x) : { name : str, description : str } },
    cardTypes : { [x : str] CardType(x) : "*" },
    customers : { [x : str] CustId(x) : (Customer x) },
    purchaseIds : { [p : str] PurchaseId(p) : "*" },
    myAnonymousDict : { [x, y, z : str] : str }
  }

/-- info: Examples.ECommerce.isSchema : IsSchema ECommerce -/
#guard_msgs in
#check ECommerce.isSchema

/--
info: Examples.ECommerce.hasKind : HasKind ECommerce.preds [] [] ECommerce.body Kind.star
-/
#guard_msgs in
#check ECommerce.hasKind

-- The kernel checked the theorems by evaluating the kind checker; no extra axioms are involved.
/-- info: 'Examples.ECommerce.isSchema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECommerce.isSchema

-- The `schema` command also proved that every predicate is observable.
/-- info: Examples.ECommerce.observable : ECommerce.observable = true -/
#guard_msgs in
#check ECommerce.observable

-- The `schema` command also computed the normal form of the body: the first-order tree of
-- dictionaries, records and refinements that the type definitions describe. The comments give the
-- type definition in which each part was written.
/-- info: Examples.ECommerce.normalize_eq : ECommerce.normalize = some ECommerce.normalForm -/
#guard_msgs in
#check ECommerce.normalize_eq

/--
info: {
  items : { [x : str] ItemId(x) : {
    name : str,
    description : str
  } },
  cardTypes : { [x : str] CardType(x) : "*" },
  customers : { [x : str] CustId(x) : /- in Customer -/ {
    name : str,
    purchases : { [p : str] in PurchaseId(p) : /- in Purchase -/ {
      itemId : { x' : str | ItemId(x') },
      cardId : { x' : str | CardId(x, x') }
    } },
    card : { [card : str] CardId(x, card) : /- in Card -/ {
      billingAddr : str,
      cardType : { x' : str | CardType(x') }
    } }
  } },
  purchaseIds : { [p : str] PurchaseId(p) : "*" },
  myAnonymousDict : { [x : str] : { [y : str] : { [z : str] : str } } }
}
-/
#guard_msgs in
#eval IO.println ECommerce.showNormalForm

-- The location of each predicate, in declaration order (`ItemId` is predicate 0).
/--
info: ItemId at ^items(item)
CustId at ^customers(cust)
PurchaseId at ^purchaseIds(purchase)
CardType at ^cardTypes(cardType)
CardId at ^customers(cust,"card",card)
-/
#guard_msgs in
#eval (List.range 5).forM fun i => IO.println (ECommerce.showLocation i)

-- A declared predicate has one number everywhere in the schema. The requirement `CustId(cust)`
-- of `CardId` refers to `CustId` as the declared predicate 1, and to the formal `cust` as the
-- variable 0.
/-- info: some [{ head := Atom.glob 1, args := [Atom.var 0] }] -/
#guard_msgs in
#eval ECommerce.preds[4]?.map (·.2.reqs)

-- `toString` prints a schema in the concrete syntax, recovering the derived forms.
/--
info: predicates ItemId(item : str) CustId(cust : str) PurchaseId(purchase : str) CardType(cardType : str) CardId(cust : str, card : str | CustId(cust)) end type Card = { billingAddr : str, cardType : { x : str | CardType(x) } } type Purchase = (cust : str) => prf CustId(cust) => { itemId : { x : str | ItemId(x) }, cardId : { x : str | CardId(cust, x) } } type Customer = (cust : str) => prf CustId(cust) => { name : str, purchases : { [p : str] in PurchaseId(p) : (Purchase cust) }, card : { [card : str] CardId(cust, card) : Card } } in { items : { [x : str] ItemId(x) : { name : str, description : str } }, cardTypes : { [x : str] CardType(x) : "*" }, customers : { [x : str] CustId(x) : (Customer x) }, purchaseIds : { [p : str] PurchaseId(p) : "*" }, myAnonymousDict : { [x : str, y : str, z : str] : str } }
-/
#guard_msgs in
#eval IO.println (toString ECommerce)

end Examples

-- C : pred(s : str),  B : pred(s : str | C(s)),  C("k"),  A : pred(a : str | B("k"))
