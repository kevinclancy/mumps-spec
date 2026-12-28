/-!
# Abstract syntax of the SchemaTypes surface language

This file defines the abstract syntax of the surface language of SchemaTypes
(see `doc/surface-and-core.tex` in the SchemaTypes repository, section "Surface syntax").

## Variables

Index variables are represented by de Bruijn indices: `Atom.var 0` refers to the innermost
enclosing index binder. Every binder also stores the name that the schema author wrote, as a
*name hint*. Name hints are used only for printing; no judgment looks at them. This is the same
convention as Lean's own `Expr`.

Type variables live in a separate namespace and are also represented by de Bruijn indices,
into the kind context `Γ`.

## Declared predicates are global

The predicates declared in the `predicates` block of a schema are not index variables. They live in
their own context `Δ` (see `PCtx`), in declaration order, and an atom refers to the `i`-th of them
as `Atom.glob i`. Substitution leaves `glob` alone, so a declared predicate has the same number
everywhere in a schema, and nothing about it shifts when a binder is crossed. Predicate variables
bound by an index abstraction `(P : pred S) => τ` are ordinary index variables.

## Proofs are hypotheses, not variables

In the paper presentation, a proof parameter `b : prf φ` is an ordinary index variable. Proofs are
irrelevant, however, and well-sorted formulas never mention proof variables. We therefore do not
give proofs de Bruijn indices. A proof parameter is represented by a *non-binding* former:

* the kind `(b : prf φ) -> κ` is `Kind.imp φ κ`;
* the type `(b : prf φ) => τ` is `Ty.plam φ τ`.

When the checker goes under one of these formers, it adds `φ` to the sort context as a
*hypothesis* (see `Entry.hyp`), which does not occupy a de Bruijn slot. As a consequence, the
guards of a dictionary and the value type of a dictionary are all in the scope of exactly one
binder (the key), and the proof section of a predicate signature is in the scope of exactly the
string formals.

The only surface programs this rules out are those that pass a named proof variable explicitly as
the argument of an index application. Such applications are never needed, because rule
`K-IndApp` discharges proof parameters automatically.
-/

namespace SchemaTypes.Surface

/-- The place of a field in a packed string. A program reads each with one or two functions of MUMPS
(`Slot.read`). -/
inductive Slot where
  /-- A field between delimiters: it comes after the first occurrences of the characters `before`, in
  order, and extends to the first occurrence of `after`, or to the end if it is the last field. In
  MUMPS, `$PIECE`. -/
  | piece (before : List Char) (after : Option Char)
  /-- The number at the beginning of the string. In MUMPS, a unary `+`. -/
  | num
  /-- What follows the number at the beginning of the string. In MUMPS, `$EXTRACT`. -/
  | rest
  deriving DecidableEq, Repr, Inhabited

/-- An atom is an index variable, a declared predicate, a string literal, or a field of an atom.
Atoms are the only indices that can be passed as arguments. -/
inductive Atom where
  /-- An index variable, as a de Bruijn index. -/
  | var (i : Nat)
  /-- The declared predicate `i` of the schema, counting from `0` in declaration order. -/
  | glob (i : Nat)
  /-- A string literal. -/
  | lit (s : String)
  /-- `e.ℓ`: a field of the packed string `e`, whose sort is a tuple. The field is given by its slot:
  the delimiters that surround it, or its side of the end of a number. The name `ℓ` that the schema
  author wrote is resolved to this position, because field names are only documentation: subsorting
  ignores them, but keeps the delimiters. -/
  | proj (e : Atom) (s : Slot)
  deriving DecidableEq, Repr, Inhabited

/-- A predicate applied to all of its string arguments, `P(e₁, …, eₙ)`.

The head is an `Atom` rather than a variable so that substitution of atoms for variables is a
total, uniform operation. Formula formation rejects heads that are not predicate variables. -/
structure PredApp where
  head : Atom
  args : List Atom
  deriving DecidableEq, Repr, Inhabited

/-- Formulas: the trivial proposition, or a predicate application. -/
inductive Formula where
  | true
  | app (α : PredApp)
  deriving DecidableEq, Repr, Inhabited

/-- String sorts. Every string sort is a subsort of `str`.

`str+`, `num` and `pos` are not in the specification, and neither are the formers after them, which
describe strings that are packed out of smaller strings, as MUMPS programs do with `$PIECE`.
`tuple`, `union` and `without` come from the SchemaTypes2 implementation. `numTuple` and `only` are
for strings such as `RP200'X`, in which flags, a type and a number follow each other without
delimiters. -/
inductive StrSort where
  /-- `str`: all strings -/
  | str
  /-- `str+`: the nonempty strings. This sort is not in the specification; it is the sort of the
  strings that can be MUMPS subscripts. -/
  | strPlus
  /-- `lit s`: only the string `s` -/
  | lit (s : String)
  /-- `num`: the MUMPS canonical numbers, such as `0`, `-3` and `2.5`; or `pos`, the positive ones,
  if `pos` (`isCanon`). These are the strings that MUMPS collates as numbers when they are
  subscripts. -/
  | num (pos : Bool)
  /-- `tuple { x₀ : c₀ : d₁, x₁ : c₁ : d₂, …, xₙ : cₙ }`: a character-delimited tuple, the strings
  `s₀ d₁ s₁ d₂ … sₙ` with each `sᵢ` of sort `cᵢ`. The field `x₀ : c₀` comes first, and `rest`
  holds each later field with the delimiter that precedes it. The Boolean says whether the field is
  *optional*, written `x? : c`: then a string may stop before the delimiter, and the field and all
  those after it read as the empty string, as with `$PIECE`. The field names are documentation: no
  judgment looks at them. -/
  | tuple (x : String) (c : StrSort) (rest : List (Char × Bool × String × StrSort))
  /-- `tuple + { x : num, y : c }`: a canonical number, positive if `pos`, followed directly by a
  string of sort `c`. The number ends where a unary `+` stops reading, so `c` may not begin with a
  character that could continue it. -/
  | numTuple (x : String) (pos : Bool) (y : String) (c : StrSort)
  /-- `(c₁ | … | cₙ)`: a prefix-discriminated union, the strings of any of the sorts `cᵢ`. -/
  | union (alts : List StrSort)
  /-- `(c from d₁, …, dₖ)`: the strings of sort `c` in which only the characters `dᵢ` occur, in any
  order and number. For sets of flags, such as `RI`. -/
  | only (c : StrSort) (cs : List Char)
  /-- `(c without d₁, …, dₖ)`: the strings of sort `c` in which none of the characters `dᵢ`
  occurs. A field of a tuple needs such a sort, because it must exclude the delimiter that
  follows it. -/
  | without (c : StrSort) (cs : List Char)
  deriving Repr, Inhabited

/-! `StrSort` is a nested inductive type, for which Lean cannot derive `DecidableEq`. We decide
equality by structural recursion, so that the kernel can evaluate it. -/

mutual
def StrSort.decEq : (a b : StrSort) → Decidable (a = b)
  | .str, .str => isTrue rfl
  | .strPlus, .strPlus => isTrue rfl
  | .lit s, .lit t =>
    if h : s = t then isTrue (h ▸ rfl) else isFalse fun e => by injection e; contradiction
  | .num p, .num q =>
    if h : p = q then isTrue (h ▸ rfl) else isFalse fun e => by injection e; contradiction
  | .tuple x c r, .tuple x' c' r' =>
    if hx : x = x' then
      match StrSort.decEq c c', StrSort.decEqRest r r' with
      | isTrue hc, isTrue hr => isTrue (by subst hx hc hr; rfl)
      | isFalse hc, _ => isFalse fun e => by injection e; contradiction
      | _, isFalse hr => isFalse fun e => by injection e; contradiction
    else isFalse fun e => by injection e; contradiction
  | .union a, .union b =>
    match StrSort.decEqList a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse fun e => by injection e; contradiction
  | .without c cs, .without c' cs' | .only c cs, .only c' cs' =>
    if hcs : cs = cs' then
      match StrSort.decEq c c' with
      | isTrue hc => isTrue (by subst hc hcs; rfl)
      | isFalse hc => isFalse fun e => by injection e; contradiction
    else isFalse fun e => by injection e; contradiction
  | .numTuple x p y c, .numTuple x' p' y' c' =>
    if hx : x = x' ∧ p = p' ∧ y = y' then
      match StrSort.decEq c c' with
      | isTrue hc => isTrue (by obtain ⟨rfl, rfl, rfl⟩ := hx; subst hc; rfl)
      | isFalse hc => isFalse fun e => by injection e; contradiction
    else isFalse fun e => by injection e with h₁ h₂ h₃; exact hx ⟨h₁, h₂, h₃⟩
  | .str, .strPlus | .str, .lit _ | .str, .num _ | .str, .tuple .. | .str, .numTuple ..
  | .str, .union _ | .str, .without .. | .str, .only .. | .strPlus, .str | .strPlus, .lit _
  | .strPlus, .num _ | .strPlus, .tuple .. | .strPlus, .numTuple .. | .strPlus, .union _
  | .strPlus, .without .. | .strPlus, .only .. | .lit _, .str | .lit _, .strPlus
  | .lit _, .num _ | .lit _, .tuple .. | .lit _, .numTuple .. | .lit _, .union _
  | .lit _, .without .. | .lit _, .only .. | .num _, .str | .num _, .strPlus | .num _, .lit _
  | .num _, .tuple .. | .num _, .numTuple .. | .num _, .union _ | .num _, .without ..
  | .num _, .only .. | .tuple .., .str | .tuple .., .strPlus | .tuple .., .lit _
  | .tuple .., .num _ | .tuple .., .numTuple .. | .tuple .., .union _ | .tuple .., .without ..
  | .tuple .., .only .. | .numTuple .., .str | .numTuple .., .strPlus | .numTuple .., .lit _
  | .numTuple .., .num _ | .numTuple .., .tuple .. | .numTuple .., .union _
  | .numTuple .., .without .. | .numTuple .., .only .. | .union _, .str | .union _, .strPlus
  | .union _, .lit _ | .union _, .num _ | .union _, .tuple .. | .union _, .numTuple ..
  | .union _, .without .. | .union _, .only .. | .without .., .str | .without .., .strPlus
  | .without .., .lit _ | .without .., .num _ | .without .., .tuple ..
  | .without .., .numTuple .. | .without .., .union _ | .without .., .only .. | .only .., .str
  | .only .., .strPlus | .only .., .lit _ | .only .., .num _ | .only .., .tuple ..
  | .only .., .numTuple .. | .only .., .union _ | .only .., .without .. =>
    isFalse nofun
def StrSort.decEqRest : (a b : List (Char × Bool × String × StrSort)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | (d, o, y, e) :: r, (d', o', y', e') :: r' =>
    if hd : d = d' ∧ o = o' ∧ y = y' then
      match StrSort.decEq e e', StrSort.decEqRest r r' with
      | isTrue he, isTrue hr => isTrue (by obtain ⟨rfl, rfl, rfl⟩ := hd; subst he hr; rfl)
      | isFalse he, _ => isFalse fun h => by
        injection h with h; injection h with _ h; injection h with _ h; injection h; contradiction
      | _, isFalse hr => isFalse fun h => by injection h; contradiction
    else isFalse fun h => by
      injection h with h; injection h with h₁ h; injection h with h₂ h; injection h with h₃
      exact hd ⟨h₁, h₂, h₃⟩
  | [], _ :: _ | _ :: _, [] => isFalse nofun
def StrSort.decEqList : (a b : List StrSort) → Decidable (a = b)
  | [], [] => isTrue rfl
  | a :: r, b :: r' =>
    match StrSort.decEq a b, StrSort.decEqList r r' with
    | isTrue ha, isTrue hr => isTrue (by subst ha hr; rfl)
    | isFalse ha, _ => isFalse fun h => by injection h; contradiction
    | _, isFalse hr => isFalse fun h => by injection h; contradiction
  | [], _ :: _ | _ :: _, [] => isFalse nofun
end

instance : DecidableEq StrSort := StrSort.decEq

/-- A functional dependency `x₁, …, xₘ -> y₁, …, yₖ` among the formals of a predicate signature:
any two tuples of the predicate that agree on the formals `lhs` agree on the formals `rhs`. Formals
are given by position, counting from `0`, so a dependency is unaffected by substitution. -/
structure FunDep where
  /-- The determining formals. -/
  lhs : List Nat
  /-- The determined formals. -/
  rhs : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- The signature of an `n`-ary predicate,
`(a₁ : c₁, …, aₙ : cₙ | α₁, …, αₘ) where X₁ -> Y₁; …; Xₖ -> Yₖ`.

The requirements `reqs` (the *proof section*) are in the scope of the formals: inside a
requirement, `Atom.var i` with `i < n` refers to the formal `aᵢ₊₁`, `Atom.var (n + j)` refers
to the variable `j` of the enclosing context, and `Atom.glob j` to a declared predicate.

The functional dependencies `fds` bound the predicate from above: they say which of its formals
determine which others. -/
structure PredSig where
  /-- The string section: name hints and string sorts of the formals, in order. -/
  formals : List (String × StrSort)
  /-- The proof section: propositions that must hold wherever the predicate is applied. -/
  reqs : List PredApp
  /-- The functional dependencies among the formals. -/
  fds : List FunDep := []
  deriving DecidableEq, Repr, Inhabited

/-- The string sorts of the formals of a signature. -/
def PredSig.sorts (S : PredSig) : List StrSort := S.formals.map Prod.snd

/-- The number of string formals of a signature. -/
def PredSig.arity (S : PredSig) : Nat := S.formals.length

/-- Sorts of index variables: strings and predicates.

(The paper's third form of sort, `prf φ`, is represented by hypotheses; see the module
documentation.) -/
inductive IdxSort where
  | str (c : StrSort)
  | pred (S : PredSig)
  deriving DecidableEq, Repr, Inhabited

/-- Kinds. -/
inductive Kind where
  /-- `*`: proper types -/
  | star
  /-- `**`: populated proper types -/
  | starPlus
  /-- `κ -> ρ`: type-to-type operators -/
  | arrow (κ ρ : Kind)
  /-- `(x : q) -> κ`: index-to-type operators. Binds an index variable in `κ`. -/
  | all (x : String) (q : IdxSort) (κ : Kind)
  /-- `(b : prf φ) -> κ`: operators that require a proof of `φ`. Binds no variable; `κ` is
  checked under the hypothesis `φ`. -/
  | imp (φ : Formula) (κ : Kind)
  deriving DecidableEq, Repr, Inhabited

/-- How the keys of a dictionary relate to the strings that satisfy its guards. -/
inductive DictMode where
  /-- `{[x : c] φ₁, …, φₖ : τ}`: the total reading. Every string that satisfies the guards maps to
  a member of the value type, so when the value type is populated, the keys are exactly those
  strings. -/
  | total
  /-- `{[x : c] in φ₁, …, φₖ : τ}`: the keys present are some of the strings that satisfy the
  guards. -/
  | subset
  deriving DecidableEq, Repr, Inhabited

/-- A branch `| c x => ψ₁, …, ψₖ` of a `case`: the clauses `ψ₁, …, ψₖ` on a string `x` of sort
`c`. The variable `x` is bound in them. The type `α` is that of clauses in types, and that of
normalized clauses in normal forms. -/
structure Branch (α : Type) where
  x : String
  c : StrSort
  body : List α
  deriving Repr, Inhabited

/-- The union of the sorts of the branches of a `case`. -/
def Branch.sort {α : Type} (bs : List (Branch α)) : StrSort := .union (bs.map (·.c))

/-- A *clause* on the string of a refinement: a formula, or a `case` over the alternatives of a
union. Clauses are not propositions of the index level: they cannot be guards or be proven, so
nothing compares them. -/
inductive Clause where
  /-- `φ`: the formula holds. -/
  | holds (φ : Formula)
  /-- `case e of | c₁ x₁ => … | cₙ xₙ => …`: the clauses of the branch whose sort `cᵢ` admits the
  string `e` hold of it. The sorts of the branches cover the sort of `e` and are discriminated by
  prefixes, so exactly one branch applies. Its variable `xᵢ` stands for `e`, but has the smaller
  sort `cᵢ`, so the fields that only this alternative has can be named. -/
  | cases (e : Atom) (branches : List (Branch Clause))
  deriving Repr, Inhabited

/-- The *root* of a node type: the string stored at the node itself, `@ : {x : c | ψ₁, …, ψₖ}`, or
`@? : {x : c | ψ₁, …, ψₖ}` if the node need not hold one. The string is a string `x` of sort `c`
that satisfies the clauses; they bind `x`. The type `F` is a list of clauses in types, and a
list of normalized clauses in normal forms. -/
structure Root (F : Type) where
  x : String
  c : StrSort
  φ : F
  /-- Whether the node must hold a string (`@`) or may hold none (`@?`). -/
  required : Bool
  deriving DecidableEq, Repr, Inhabited

/-- A *key family* of a node type, `[x : c] φ₁, …, φₖ : τ` or `[x : c] in φ₁, …, φₖ : τ`: the
keys `x` of sort `c` that satisfy the guards, each mapped to a member of the value type `τ`; `mode`
says whether every such string is covered. The key `x` is bound in the guards and in `τ`. The types
`G` of the guards and `α` of the value type are those of types or of normal forms. -/
structure Family (G α : Type) where
  x : String
  c : StrSort
  mode : DictMode
  guards : List G
  body : α
  deriving Repr, Inhabited

/-- The label of an *optional field* `ℓ? : τ`, the short form of the subset family `[_ : "ℓ"] : τ`,
which has at most the key `ℓ`. The anonymous name tells the short form from a family that was
written out. Only the printer and the error messages distinguish the two. -/
def Family.optLabel? {G α : Type} : Family G α → Option String
  | ⟨"_", .lit l, .subset, [], _⟩ => if l == "" then none else some l
  | _ => none

/-- Types. -/
inductive Ty where
  /-- A type variable, as a de Bruijn index into the kind context. -/
  | var (X : Nat)
  /-- `{ @ : ρ, ℓ₁ : τ₁, …, ℓₙ : τₙ, F₁, …, Fₘ }`: a *node type*. A node may hold a string, its
  root `ρ`, and has children: one at each label `ℓᵢ`, and one at each key of each key family `Fⱼ`.
  A record, a dictionary and a string refinement are the node types with only labels, only one
  family, and only a root (`Ty.record`, `Ty.dict` and `Ty.refine`). -/
  | node (root : Option (Root (List Clause))) (fields : List (String × Ty))
      (fams : List (Family Formula Ty))
  /-- `(x : q) => τ`: index-to-type abstraction. Binds the index variable `x` in `τ`. -/
  | ilam (x : String) (q : IdxSort) (body : Ty)
  /-- `(b : prf φ) => τ`: proof abstraction. Binds no variable; `τ` is checked under `φ`. -/
  | plam (φ : Formula) (body : Ty)
  /-- `(X :: κ) => τ`: type-to-type abstraction. Binds the type variable `X` in `τ`. -/
  | tlam (X : String) (κ : Kind) (body : Ty)
  /-- `τ σ` (concretely `(τ !σ)`): type application. -/
  | tapp (τ σ : Ty)
  /-- `τ [e]` (concretely `(τ e)`): index application. -/
  | iapp (τ : Ty) (e : Atom)
  /-- `type X = τ in σ`: type definition. Binds the type variable `X` in `σ`. -/
  | tlet (X : String) (τ σ : Ty)
  deriving Repr, Inhabited

/-! The record, the dictionary and the string refinement of the specification are node types of
special shapes. They can be used as constructors and in patterns. -/

/-- `{ℓ₁ : τ₁, …, ℓₙ : τₙ}`: a record, the node type with only labels. -/
@[match_pattern, reducible] def Ty.record (fields : List (String × Ty)) : Ty := .node none fields []

/-- `{[x : c] φ₁, …, φₖ : τ}` or `{[x : c] in φ₁, …, φₖ : τ}`: a dictionary, the node type with
only one key family. -/
@[match_pattern, reducible] def Ty.dict (x : String) (c : StrSort) (mode : DictMode)
    (guards : List Formula) (body : Ty) : Ty :=
  .node none [] [⟨x, c, mode, guards, body⟩]

/-- `{x : c | ψ₁, …, ψₖ}`: a string refinement, the node type with only a required root. -/
@[match_pattern, reducible] def Ty.refine (x : String) (c : StrSort) (ψs : List Clause) : Ty :=
  .node (some ⟨x, c, ψs, true⟩) [] []

/-- Whether a node type with root `r` must hold a string at its root. -/
def Root.req? {F : Type} : Option (Root F) → Bool
  | some r => r.required
  | none => false

/-- A predicate context `Δ`: the declared predicates of a schema, with their names and signatures,
in declaration order. `Atom.glob i` refers to `Δ[i]`. The signature of `Δ[i]` may mention only
the predicates declared before it, so a signature is closed: it mentions no index variable other
than its own formals. -/
abbrev PCtx := List (String × PredSig)

/-- A schema `predicates P₁ S₁ … Pₙ Sₙ end τ`: the predicates it declares, and its body.

The predicates are the parameters of the schema, not part of a type. The body is a type in the
scope of all of them: inside `body`, `Atom.glob 0` refers to `P₁` and `Atom.glob (n - 1)` to `Pₙ`.
Each signature `Sᵢ` is in the scope of `P₁, …, Pᵢ₋₁`. A schema without a `predicates` block has
`preds = []`. -/
structure Schema where
  /-- The declared predicates, in declaration order. -/
  preds : PCtx
  /-- The body. -/
  body : Ty
  deriving Repr, Inhabited

/-! ## Substitution of atoms for index variables -/

/-- Shift the variable of an atom up by `k`. -/
def Atom.shift (k : Nat) : Atom → Atom
  | .var i => .var (i + k)
  | .glob i => .glob i
  | .lit s => .lit s
  | .proj e s => .proj (e.shift k) s

/-- A substitution maps each de Bruijn index to an atom. -/
abbrev Subst := Nat → Atom

namespace Subst

/-! A substitution acts only on index variables: declared predicates and literals are left alone. -/

/-- The substitution that shifts every variable up by `k`. -/
def shift (k : Nat := 1) : Subst := fun i => .var (i + k)

/-- `σ.liftN n` is `σ` pushed under `n` binders: the `n` innermost variables are left alone, and
the results of `σ` are shifted past them. -/
def liftN (n : Nat) (σ : Subst) : Subst := fun i =>
  if i < n then .var i else (σ (i - n)).shift n

/-- `single e` instantiates the innermost binder with `e` and shifts the other variables down. -/
def single (e : Atom) : Subst
  | 0 => e
  | i + 1 => .var i

/-- `ofList args` instantiates the `n = args.length` innermost binders (the formals of a predicate
signature) with `args`, sending variable `i < n` to `args[i]`, and shifts the other variables
down by `n`. -/
def ofList (args : List Atom) : Subst := fun i =>
  if h : i < args.length then args[i] else .var (i - args.length)

end Subst

def Atom.subst (σ : Subst) : Atom → Atom
  | .var i => σ i
  | .glob i => .glob i
  | .lit s => .lit s
  | .proj e s => .proj (e.subst σ) s

def PredApp.subst (σ : Subst) (α : PredApp) : PredApp :=
  ⟨α.head.subst σ, α.args.map (Atom.subst σ)⟩

def Formula.subst (σ : Subst) : Formula → Formula
  | .true => .true
  | .app α => .app (α.subst σ)

def PredSig.subst (σ : Subst) (S : PredSig) : PredSig :=
  { S with reqs := S.reqs.map (PredApp.subst (σ.liftN S.formals.length)) }

def IdxSort.subst (σ : Subst) : IdxSort → IdxSort
  | .str c => .str c
  | .pred S => .pred (S.subst σ)

def Kind.subst (σ : Subst) : Kind → Kind
  | .star => .star
  | .starPlus => .starPlus
  | .arrow κ ρ => .arrow (κ.subst σ) (ρ.subst σ)
  | .all x q κ => .all x (q.subst σ) (κ.subst (σ.liftN 1))
  | .imp φ κ => .imp (φ.subst σ) (κ.subst σ)

/-- Shift the free variables of a formula past one new binder. -/
def Formula.shift (φ : Formula) : Formula := φ.subst (Subst.shift 1)

/-- Shift the free variables of a sort past one new binder. -/
def IdxSort.shift (q : IdxSort) : IdxSort := q.subst (Subst.shift 1)

/-- Shift the free variables of a kind past one new binder. -/
def Kind.shift (κ : Kind) : Kind := κ.subst (Subst.shift 1)

/-- `κ.inst e` is `κ[e/a]`, where `a` is the variable bound by an enclosing `Kind.all`. -/
def Kind.inst (κ : Kind) (e : Atom) : Kind := κ.subst (Subst.single e)

/-- `α.inst args` is `α[ē/ā]`, where `ā` are the formals of the signature whose proof section
contains `α`. -/
def PredApp.inst (α : PredApp) (args : List Atom) : PredApp := α.subst (Subst.ofList args)

/-- The join of the kinds of the fields of a node type: `**` if some field is populated, and `*`
otherwise. -/
def Kind.join (κs : List Kind) : Kind :=
  if Kind.starPlus ∈ κs then .starPlus else .star

/-- What the root `r` contributes to the kind of a node type: a node that must hold a string is
populated. The kind of a node type is the join of this and the kinds of its fields. -/
def Kind.ofRoot {F : Type} (r : Option (Root F)) : List Kind :=
  if Root.req? r then [.starPlus] else []

end SchemaTypes.Surface
