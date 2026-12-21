import SchemaTypes.Semantics.Normal

/-!
# Observable predicates

A predicate `P` of a schema is *observable* when the database determines it: there is a location
`^g(…)`, computed from the arguments of `P`, such that in every conforming database `P(t₁, …, tₙ)`
holds exactly when `$DATA` is true at that location. The typical location is the entry of a total
dictionary guarded by `P`, whose value type is populated.

## The check works on the normal form

The check runs on the normal form of the schema (`Schema.normalize`, see
`SchemaTypes.Semantics.Normal`), a first-order tree of node types in which every guard is a
declared predicate applied to keys and literals. `Schema.conforms_iff` transfers its result to the
schema itself.

A *path template* (`List Seg`) describes the location: a field label, or a component `tₘ` of the
tuple, at each step. `locCheck Δ N i π` walks the normal form `N` along `π`. A component selects
the key family of its node whose key sort includes the sort of the component (a *dictionary* on
the path), so its guards become facts about the tuple, by renaming each key to its component. The
check requires that

* every dictionary on the path is total, and its key sort admits the component used as its key;
* every dictionary on the path is *exclusive* in its node: its key sort is disjoint from the labels
  and from the key sorts of the node's other families, so that data at the key belongs to it (the
  kind checker guarantees this for every family, by `Family.Separate`);
* every guard on the path follows from `P(t₁, …, tₙ)`: it is `P(t₁, …, tₙ)` itself, or a
  requirement of `P`'s signature;
* some dictionary on the path is guarded by `P(t₁, …, tₙ)`;
* every component of the tuple is the key of some dictionary on the path; and
* the value type of the last dictionary is populated: a node with a required root, or with a
  populated field.

`locCheck_sound` states that the check is sound.

`candidates` searches the normal form for path templates, and `observableCheck` checks every
predicate of a schema with the first template that passes. Only `locCheck` is trusted: the search
just proposes templates.
-/

namespace SchemaTypes.Surface.Obs

/-! ## Path templates -/

/-- A step of a path template: a field label, or a key of a family that is component `m` of the
tuple. -/
inductive Seg where
  | field (l : String)
  | comp (m : Nat)
  deriving DecidableEq, Repr

/-- The location that a path template denotes for the tuple `ts`. -/
def Seg.inst (ts : List String) : List Seg → List String
  | [] => []
  | .field l :: π => l :: Seg.inst ts π
  | .comp m :: π => ts.getD m "" :: Seg.inst ts π

/-! ## Renaming keys to components -/

/-- Rename the keys of an atom. -/
def renameAtom (f : Nat → Nat) : NAtom → NAtom
  | .key ℓ => .key (f ℓ)
  | .lit s => .lit s
  | .proj a before after => .proj (renameAtom f a) before after

/-- Rename the keys of an application. -/
def renameApp (f : Nat → Nat) (a : NApp) : NApp := ⟨a.pred, a.args.map (renameAtom f)⟩

/-- The renaming that sends the key at level `ℓ` to the component `comps[ℓ]` of a tuple of length
`n`. A level beyond `comps` goes to `n`, which no component has. -/
def toComps (comps : List Nat) (n : Nat) (ℓ : Nat) : Nat := comps.getD ℓ n

/-- The keys of the dictionaries keyed by the components `comps` of the tuple `ts`. -/
def keysOf (ts : List String) (comps : List Nat) : List String := comps.map (ts.getD · "")

theorem renameApp_holds {ρ : Interp} {ts : List String} {n : Nat} (hn : ts.length = n)
    (comps : List Nat) (a : NApp) :
    (renameApp (toComps comps n) a).Holds ρ ts ↔ a.Holds ρ (keysOf ts comps) := by
  obtain ⟨i, args⟩ := a
  simp only [renameApp, NApp.holds_mk, List.map_map]
  suffices h : NAtom.str ts ∘ renameAtom (toComps comps n) = NAtom.str (keysOf ts comps) by
    rw [h]
  funext x
  induction x with
  | lit s => rfl
  | proj a b f ih =>
    simp only [Function.comp_apply] at ih
    simp only [Function.comp_apply, renameAtom, NAtom.str_proj, ih]
  | key ℓ =>
    simp only [Function.comp_apply, renameAtom, NAtom.str_key, toComps, keysOf]
    by_cases hℓ : ℓ < comps.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hℓ]
    · have h₁ : comps.getD ℓ n = n := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : comps.length ≤ ℓ)]
      have h₂ : ts.getD n "" = "" := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : ts.length ≤ n)]
      rw [h₁, h₂]
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simpa using (by omega : comps.length ≤ ℓ))]

/-! ## Walking along a path -/

/-- A key family on a path: its key sort, mode, key component, guards (renamed to components of
the tuple), and provenance. `excl` says that the keys of the family are keys of no other entry of
its node: its key sort is disjoint from the labels and from the key sorts of the other families. -/
structure Level where
  sort : StrSort
  mode : DictMode
  comp : Nat
  guards : List NApp
  src : List String
  excl : Bool

def findField (l : String) : List (String × NTy) → Option NTy
  | [] => none
  | (l', N) :: fs => if l' = l then some N else findField l fs

theorem findField_mem {l : String} : ∀ {fs : List (String × NTy)} {N : NTy},
    findField l fs = some N → (l, N) ∈ fs
  | [], _, h => by simp [findField] at h
  | (l', N') :: fs, N, h => by
    simp only [findField] at h
    split at h
    · rename_i hl; simp only [Option.some.injEq] at h; subst hl; subst h; exact .head _
    · exact .tail _ (findField_mem h)

/-- The families of a node, split at a family: those before it, the family, and those after. -/
abbrev FamSplit := List (Family NApp NTy) × Family NApp NTy × List (Family NApp NTy)

/-- Split the families at the first whose key sort includes `s`. -/
def splitFam (s : StrSort) : List (Family NApp NTy) → Option FamSplit
  | [] => none
  | F :: Fs =>
    if StrSort.le s F.c then some ([], F, Fs)
    else (splitFam s Fs).map fun (pre, G, post) => (F :: pre, G, post)

/-- The family that a key component of sort `s` selects: the first whose key sort includes `s`, or
else the first family (the check then fails, and says why). -/
def chooseFam (s : StrSort) (Fs : List (Family NApp NTy)) : Option FamSplit :=
  match splitFam s Fs, Fs with
  | some r, _ => some r
  | none, F :: Fs => some ([], F, Fs)
  | none, [] => none

theorem splitFam_eq {s : StrSort} : ∀ {Fs pre post : List (Family NApp NTy)} {F : Family NApp NTy},
    splitFam s Fs = some (pre, F, post) → Fs = pre ++ F :: post
  | [], _, _, _, h => by simp [splitFam] at h
  | G :: Fs, pre, post, F, h => by
    simp only [splitFam] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl
    · simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨pre', G', post', h', he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      simp [splitFam_eq h']

theorem chooseFam_eq {s : StrSort} {Fs pre post : List (Family NApp NTy)} {F : Family NApp NTy}
    (h : chooseFam s Fs = some (pre, F, post)) : Fs = pre ++ F :: post := by
  unfold chooseFam at h
  split at h
  · rename_i r hr; simp only [Option.some.injEq] at h; subst h; exact splitFam_eq hr
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · simp at h

/-- The keys of the family `F` are not among the labels `ls`, nor keys of the families
`others`. -/
def exclusive (ls : List String) (others : List (Family NApp NTy)) (F : Family NApp NTy) : Bool :=
  ls.all (fun l => F.c.disc.disjoint (.exact l.toList)) &&
    others.all (fun G => G.c.disc.disjoint F.c.disc)

theorem exclusive_sound {ls : List String} {others : List (Family NApp NTy)} {F : Family NApp NTy}
    (h : exclusive ls others F = true) {t : String} (ht : F.c.Admits t) :
    t ∉ ls ∧ ∀ G ∈ others, ¬ G.c.Admits t := by
  simp only [exclusive, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun hl => ?_, fun G hG hGt => ?_⟩
  · exact Disc.disjoint_sound (h.1 t hl) ht.disc (rfl : (Disc.exact t.toList).Sat t.toList)
  · exact Disc.disjoint_sound (h.2 G hG) hGt.disc ht.disc

/-- A key of a family that is exclusive in its node satisfies the guards of that family. -/
theorem key_of_exclusive {ρ : Interp} {keys : List String} {t : String}
    {fs : List (String × NTy)} {pre post : List (Family NApp NTy)} {F : Family NApp NTy}
    (hkey : t ∈ fs.map Prod.fst ∨ ∃ F' ∈ pre ++ F :: post, t ≠ "" ∧ F'.c.Admits t ∧
      ∀ a ∈ F'.guards, a.Holds ρ (keys ++ [t]))
    (hex : exclusive (fs.map Prod.fst) (pre ++ post) F = true) (ht : F.c.Admits t) :
    t ≠ "" ∧ ∀ a ∈ F.guards, a.Holds ρ (keys ++ [t]) := by
  obtain ⟨hl, ho⟩ := exclusive_sound hex ht
  rcases hkey with h | ⟨F', hF', hne, hadm, hg⟩
  · exact absurd h hl
  · simp only [List.mem_append, List.mem_cons] at hF'
    rcases hF' with h | rfl | h
    · exact absurd hadm (ho F' (List.mem_append_left _ h))
    · exact ⟨hne, hg⟩
    · exact absurd hadm (ho F' (List.mem_append_right _ h))

/-- Walk the normal form along a path template, for a tuple of length `n` whose components have
the sorts `sorts`. `comps` are the components that key the families above. A component selects the
family of its node whose key sort includes its sort (`chooseFam`). Returns the families on the
path, and the value type of the last one. -/
def walk (n : Nat) (sorts : List StrSort) (comps : List Nat) :
    NTy → List Seg → Option (List Level × NTy)
  | .node _ fs _ _, .field l :: π =>
    match findField l fs with
    | some N => walk n sorts comps N π
    | none => none
  | .node _ fs Fs src, .comp k :: π =>
    match chooseFam (sorts.getD k .str) Fs with
    | some (pre, ⟨x, c, m, gs, b⟩, post) =>
      let lv : Level := ⟨c, m, k, gs.map (renameApp (toComps (comps ++ [k]) n)), src,
        exclusive (fs.map Prod.fst) (pre ++ post) ⟨x, c, m, gs, b⟩⟩
      match π with
      | [] => some ([lv], b)
      | _ :: _ => (walk n sorts (comps ++ [k]) b π).map fun (lvs, N) => (lv :: lvs, N)
    | none => none
  | _, _ => none

/-- A family on the path is *open* for the tuple: it is total, its key sort admits the key, and
its guards hold. -/
def Level.Open (ρ : Interp) (ts : List String) (lv : Level) : Prop :=
  lv.mode = .total ∧ lv.sort.Admits (ts.getD lv.comp "") ∧ ∀ a ∈ lv.guards, a.Holds ρ ts

section Walk

variable {ρ : Interp} {ts : List String} {n : Nat} {sorts : List StrSort}

theorem keysOf_snoc (comps : List Nat) (k : Nat) :
    keysOf ts (comps ++ [k]) = keysOf ts comps ++ [ts.getD k ""] := by simp [keysOf]

/-- If every family on the path is open, the value of the last one at the location is a member
of its value type. -/
theorem walk_forward (hn : ts.length = n) : ∀ (π : List Seg) (comps : List Nat) (N : NTy)
    (lvs : List Level) (Nf : NTy) (I : Instance),
    walk n sorts comps N π = some (lvs, Nf) → NTy.Mem ρ (keysOf ts comps) N I →
    (∀ lv ∈ lvs, lv.Open ρ ts) → ∃ keys, NTy.Mem ρ keys Nf (I.subPath (Seg.inst ts π))
  | [], _, N, _, _, _, h, _, _ => by cases N <;> simp [walk] at h
  | .field l :: π, comps, .node r fs Fs src, lvs, Nf, I, h, hm, hopen => by
    simp only [walk] at h
    split at h
    · rename_i N' hf
      simp only [NTy.Mem.node_iff] at hm
      have := walk_forward hn π comps N' lvs Nf _ h (hm.2.2.1 _ (findField_mem hf)) hopen
      simpa [Seg.inst, Instance.subPath_cons] using this
    · simp at h
  | .comp k :: π, comps, .node r fs Fs src, lvs, Nf, I, h, hm, hopen => by
    simp only [walk] at h
    split at h
    · rename_i pre x c m gs b post hch
      have hmem : (⟨x, c, m, gs, b⟩ : Family NApp NTy) ∈ Fs := by
        rw [chooseFam_eq hch]; simp
      simp only [NTy.Mem.node_iff] at hm
      have hstep : m = .total → c.Admits (ts.getD k "") →
          (∀ a ∈ gs.map (renameApp (toComps (comps ++ [k]) n)), a.Holds ρ ts) →
          NTy.Mem ρ (keysOf ts (comps ++ [k])) b (I.sub (ts.getD k "")) := by
        intro hmode hadm hg
        subst hmode
        have hg' : ∀ a ∈ gs, a.Holds ρ (keysOf ts comps ++ [ts.getD k ""]) := by
          intro a ha
          have := hg _ (List.mem_map_of_mem ha)
          rwa [renameApp_holds hn, keysOf_snoc] at this
        rw [keysOf_snoc]
        exact hm.2.2.2 _ hmem _ hadm hg' trivial
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h₁, h₂, h₃⟩ := hopen _ (List.mem_singleton_self _)
        exact ⟨_, by simpa [Seg.inst, Instance.subPath_cons] using hstep h₁ h₂ h₃⟩
      · rename_i s π'
        cases hw : walk n sorts (comps ++ [k]) b (s :: π') with
        | none => simp [hw] at h
        | some res =>
          obtain ⟨lvs', Nf'⟩ := res
          simp only [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨h₁, h₂, h₃⟩ := hopen _ (List.mem_cons_self ..)
          have := walk_forward hn (s :: π') _ _ _ _ _ hw (hstep h₁ h₂ h₃)
            (fun lv hlv => hopen lv (List.mem_cons_of_mem _ hlv))
          simpa [Seg.inst, Instance.subPath_cons] using this
    · simp at h

theorem nonempty_of_subPath {I : Instance} : ∀ {p : List String},
    (I.subPath p).Nonempty → I.Nonempty
  | [], h => h
  | t :: _, h => Instance.Nonempty.of_sub (nonempty_of_subPath (I := I.sub t) h)

/-- If a value is stored at or below the location, and every family on the path is exclusive in
its node and admits its key, then every guard on the path holds, and every key on the path is a
nonempty string. -/
theorem walk_backward (hn : ts.length = n) : ∀ (π : List Seg) (comps : List Nat) (N : NTy)
    (lvs : List Level) (Nf : NTy) (I : Instance),
    walk n sorts comps N π = some (lvs, Nf) → NTy.Mem ρ (keysOf ts comps) N I →
    (I.subPath (Seg.inst ts π)).Nonempty →
    (∀ lv ∈ lvs, lv.excl = true ∧ lv.sort.Admits (ts.getD lv.comp "")) →
    ∀ lv ∈ lvs, (∀ a ∈ lv.guards, a.Holds ρ ts) ∧ ts.getD lv.comp "" ≠ ""
  | [], _, N, _, _, _, h, _, _, _ => by cases N <;> simp [walk] at h
  | .field l :: π, comps, .node r fs Fs src, lvs, Nf, I, h, hm, hne, hsel => by
    simp only [walk] at h
    split at h
    · rename_i N' hf
      simp only [NTy.Mem.node_iff] at hm
      exact walk_backward hn π comps N' lvs Nf _ h (hm.2.2.1 _ (findField_mem hf))
        (by simpa [Seg.inst, Instance.subPath_cons] using hne) hsel
    · simp at h
  | .comp k :: π, comps, .node r fs Fs src, lvs, Nf, I, h, hm, hne, hsel => by
    simp only [walk] at h
    split at h
    · rename_i pre x c m gs b post hch
      have hFs := chooseFam_eq hch
      have hmem : (⟨x, c, m, gs, b⟩ : Family NApp NTy) ∈ Fs := by rw [hFs]; simp
      simp only [NTy.Mem.node_iff] at hm
      simp only [Seg.inst, Instance.subPath_cons] at hne
      -- the level of this family is the first on the path
      have hhead : exclusive (fs.map Prod.fst) (pre ++ post) ⟨x, c, m, gs, b⟩ = true ∧
          c.Admits (ts.getD k "") := by
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact hsel _ (List.mem_singleton_self _)
        · rename_i s π'
          cases hw : walk n sorts (comps ++ [k]) b (s :: π') with
          | none => simp [hw] at h
          | some res =>
            simp only [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact hsel _ (List.mem_cons_self ..)
      have hkey₀ := hm.2.1 _ (nonempty_of_subPath hne)
      rw [hFs] at hkey₀
      have hkey := key_of_exclusive hkey₀ hhead.1 hhead.2
      have hlv : (∀ a ∈ gs.map (renameApp (toComps (comps ++ [k]) n)), a.Holds ρ ts) ∧
          ts.getD k "" ≠ "" := by
        refine ⟨?_, hkey.1⟩
        intro a ha
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
        rw [renameApp_holds hn, keysOf_snoc]
        exact hkey.2 a' ha'
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        intro lv hlv'
        simp only [List.mem_singleton] at hlv'
        subst hlv'
        exact hlv
      · rename_i s π'
        cases hw : walk n sorts (comps ++ [k]) b (s :: π') with
        | none => simp [hw] at h
        | some res =>
          obtain ⟨lvs', Nf'⟩ := res
          simp only [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have hcov : m.Covers I (ts.getD k "") := by
            cases m
            · trivial
            · exact nonempty_of_subPath hne
          have hb := hm.2.2.2 _ hmem _ hhead.2 hkey.2 hcov
          rw [← keysOf_snoc] at hb
          intro lv hlv'
          rcases List.mem_cons.mp hlv' with rfl | hlv'
          · exact hlv
          · exact walk_backward hn (s :: π') _ _ _ _ _ hw hb hne
              (fun lv hlv => hsel lv (List.mem_cons_of_mem _ hlv)) lv hlv'
    · simp at h

end Walk

/-! ## Populated types -/

mutual
/-- The type is populated: its root is required, or it has a populated field. -/
def pop : NTy → Bool
  | .node r fs _ _ => Root.req? r || popFields fs
def popFields : List (String × NTy) → Bool
  | [] => false
  | (_, N) :: fs => pop N || popFields fs
end

mutual
theorem pop_sound {ρ : Interp} : ∀ (N : NTy) (keys : List String) (I : Instance),
    pop N = true → NTy.Mem ρ keys N I → I.Nonempty
  | .node r fs _ _, keys, I, h, hm => by
    simp only [pop, Bool.or_eq_true] at h
    simp only [NTy.Mem.node_iff] at hm
    rcases h with h | h
    · cases r with
      | none => simp [Root.req?] at h
      | some r =>
        simp only [Root.req?] at h
        cases hI : I [] with
        | none => simp [hI, h] at hm
        | some s => exact ⟨[], s, hI⟩
    · exact popFields_sound fs keys I h hm.2.2.1
theorem popFields_sound {ρ : Interp} : ∀ (fs : List (String × NTy)) (keys : List String)
    (I : Instance), popFields fs = true → (∀ f ∈ fs, NTy.Mem ρ keys f.2 (I.sub f.1)) →
    I.Nonempty
  | [], _, _, h, _ => by simp [popFields] at h
  | (l, N) :: fs, keys, I, h, hm => by
    simp only [popFields, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Instance.Nonempty.of_sub (pop_sound N keys _ h (hm _ (.head _)))
    · exact popFields_sound fs keys I h (fun f hf => hm f (.tail _ hf))
end

/-! ## The check -/

/-- `P(t₁, …, tₙ)` for the predicate `i` of arity `n`. -/
def predApp (i n : Nat) : NApp := ⟨i, (List.range n).map .key⟩

/-- Check that the path template `π` locates the predicate `i` in the normal form `N`. -/
def locCheck (Δ : PCtx) (N : NTy) (i : Nat) (π : List Seg) : Bool :=
  match Δ[i]? with
  | some (_, sig) =>
    let n := sig.arity
    let E := predApp i n :: sig.reqs.filterMap (resolveApp (formalEnv 0 n))
    match walk n sig.sorts [] N π with
    | some (lvs, Nf) =>
      lvs.any (fun lv => lv.guards.contains (predApp i n)) &&
      (List.range n).all (fun m => lvs.any (·.comp == m)) &&
      lvs.all (fun lv => lv.mode == .total && decide (lv.comp < n) &&
        StrSort.le (sig.sorts.getD lv.comp .str) lv.sort && lv.excl &&
        lv.guards.all E.contains) &&
      pop Nf
    | none => false
  | none => false

/-! ## Soundness -/

section Sound

variable {ρ : Interp} {ts : List String}

theorem predApp_holds {i n : Nat} (hn : ts.length = n) :
    (predApp i n).Holds ρ ts ↔ ρ.get i ts := by
  subst hn
  suffices h : ((List.range ts.length).map NAtom.key).map (NAtom.str ts) = ts by
    simp [predApp, h]
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

/-- **Soundness of the check.** If `π` locates the predicate `i` in the normal form `N`, then in
every database that belongs to `N`, a tuple in the domain of the predicate (its components lie in
the sorts of the formals) is in the predicate exactly when a value is stored at or below its
location. Moreover, the components of the tuple are then nonempty strings, since they are keys. -/
theorem locCheck_sound {Δ : PCtx} {N : NTy} {i : Nat} {π : List Seg}
    (h : locCheck Δ N i π = true) {I : Instance} (hρ : ρ.Sat Δ) (hI : NTy.Mem ρ [] N I)
    {P : String} {sig : PredSig} (hi : Δ[i]? = some (P, sig)) (hdom : sig.Dom ts) :
    (ρ.get i ts ↔ I.Active (Seg.inst ts π)) ∧ (ρ.get i ts → ∀ t ∈ ts, t ≠ "") := by
  have hresp := (hρ.get hi).2.1
  have hts : ts.length = sig.arity := by
    simpa [PredSig.arity, PredSig.sorts] using forall₂_length hdom
  have hI' : NTy.Mem ρ (keysOf ts []) N I := hI
  simp only [locCheck, hi] at h
  split at h
  · rename_i lvs Nf hw
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq,
      decide_eq_true_eq, List.contains_iff_mem, List.mem_range] at h
    obtain ⟨⟨⟨⟨lvP, hlvP, hisP⟩, hcover⟩, hall⟩, hpop⟩ := h
    have hadmits : ∀ lv ∈ lvs, lv.sort.Admits (ts.getD lv.comp "") := by
      intro lv hlv
      obtain ⟨⟨⟨⟨-, hcomp⟩, hle⟩, -⟩, -⟩ := hall lv hlv
      exact le_admits hle (forall₂_getD hdom (by omega))
    have hback := walk_backward hts π [] N lvs Nf I hw hI'
    have hsel : ∀ lv ∈ lvs, lv.excl = true ∧ lv.sort.Admits (ts.getD lv.comp "") :=
      fun lv hlv => ⟨(hall lv hlv).1.2, hadmits lv hlv⟩
    have hiff : ρ.get i ts ↔ I.Active (Seg.inst ts π) := by
      constructor
      · intro hRts
        obtain ⟨-, hreqs⟩ := hresp ts hRts
        have hopen : ∀ lv ∈ lvs, lv.Open ρ ts := by
          intro lv hlv
          obtain ⟨⟨⟨⟨hmode, -⟩, -⟩, -⟩, hguards⟩ := hall lv hlv
          refine ⟨hmode, hadmits lv hlv, ?_⟩
          intro a ha
          rcases List.mem_cons.mp (hguards a ha) with rfl | hmem
          · exact (predApp_holds hts).mpr hRts
          · obtain ⟨r, hr, hra⟩ := List.mem_filterMap.mp hmem
            have := resolveApp_holds (ρ := ρ) (keys := [] ++ ts) hra
            rw [formalEnv_den (keys := []) (d := 0) rfl hts] at this
            exact this.mp (hreqs r hr)
        obtain ⟨keys, hm⟩ := walk_forward hts π [] N lvs Nf I hw hI' hopen
        exact pop_sound Nf keys _ hpop hm
      · intro hact
        exact (predApp_holds hts).mp ((hback hact hsel lvP hlvP).1 _ hisP)
    refine ⟨hiff, fun hRts t ht => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨lv, hlv, hc⟩ := hcover m (by omega)
    have := (hback (hiff.mp hRts) hsel lv hlv).2
    simpa [hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm] using this
  · simp at h

end Sound

/-! ## Searching for locations

The search is not trusted: it proposes path templates, and `locCheck` decides them. It lists the
dictionaries of the normal form with their paths, in which the key of the dictionary at level `ℓ`
is the placeholder `.comp ℓ`. A dictionary guarded by `P(k₁, …, kₙ)`, where `k₁, …, kₙ` are
distinct keys that include every key on the path, is a candidate: its template replaces each
placeholder by the position of the key in `P`'s arguments. -/

/-- A dictionary of a normal form: its path (with placeholders), the names of the keys by level,
its guards, and its provenance. -/
abbrev Site := List Seg × List String × List NApp × List String

mutual
/-- The key families of a normal form. -/
def explore (path : List Seg) (names : List String) : NTy → List Site
  | .node _ fs Fs src => exploreFields path names fs ++ exploreFams path names src Fs
def exploreFields (path : List Seg) (names : List String) : List (String × NTy) → List Site
  | [] => []
  | (l, N) :: fs => explore (path ++ [.field l]) names N ++ exploreFields path names fs
def exploreFams (path : List Seg) (names : List String) (src : List String) :
    List (Family NApp NTy) → List Site
  | [] => []
  | ⟨x, c, m, gs, b⟩ :: Fs =>
    let path' := path ++ [.comp names.length]
    -- the key of an optional field is its label
    let names' := names ++ [((Family.optLabel? ⟨x, c, m, gs, b⟩).map String.quote).getD x]
    (path', names', gs, src) :: explore path' names' b ++ exploreFams path names src Fs
end

/-- The template for a candidate, if `P(args)` fits it. -/
def template (path : List Seg) (args : List NAtom) : Option (List Seg) :=
  let keys := args.filterMap fun | .key ℓ => some ℓ | _ => none
  let levels := path.filterMap fun | .comp ℓ => some ℓ | .field _ => none
  if keys.length == args.length && keys.Nodup && levels.all (keys.contains ·) then
    some (path.map fun
      | .comp ℓ => .comp (keys.idxOf ℓ)
      | s => s)
  else none

/-- The candidate templates for the predicate `i`. -/
def candidates (N : NTy) (i : Nat) : List (List Seg) :=
  (explore [] [] N).flatMap fun (path, _, gs, _) =>
    gs.filterMap fun a => if a.pred == i then template path a.args else none

/-- The location of the predicate `i`: the first candidate that passes the check. -/
def locateIn (Δ : PCtx) (N : NTy) (i : Nat) : List Seg :=
  ((candidates N i).find? (locCheck Δ N i)).getD []

/-- The location of the predicate `i` of `S`, found in its normal form. -/
def _root_.SchemaTypes.Surface.Schema.locate (S : Schema) (i : Nat) : List Seg :=
  match S.normalize with
  | some N => locateIn S.preds N i
  | none => []

/-- `S` has a normal form, and every predicate of `S` is observable, at the location that `locate`
finds. -/
def _root_.SchemaTypes.Surface.Schema.observable (S : Schema) : Bool :=
  match S.normalize with
  | some N => (List.range S.preds.length).all fun i => locCheck S.preds N i (locateIn S.preds N i)
  | none => false

theorem observable_locCheck {S : Schema} (hS : S.observable = true) {i : Nat} {P : String}
    {sig : PredSig} (hi : S.preds[i]? = some (P, sig)) :
    ∃ N, S.normalize = some N ∧ locCheck S.preds N i (S.locate i) = true := by
  have hlt : i < S.preds.length := by
    apply Classical.byContradiction; intro h
    rw [List.getElem?_eq_none (by omega)] at hi; cases hi
  unfold Schema.observable at hS
  unfold Schema.locate
  split at hS
  · rename_i N hN
    exact ⟨N, hN, by simpa [hN] using List.all_eq_true.mp hS i (List.mem_range.mpr hlt)⟩
  · simp at hS

/-- **Observability.** If `S.observable`, then for every predicate `P` of `S`, in every database
that conforms to `S`, `P(ts)` holds, for a tuple `ts` in the domain of `P`, exactly when a value is
stored at or below the location of `ts`. -/
theorem _root_.SchemaTypes.Surface.Schema.observe {S : Schema} (hS : S.observable = true)
    {ρ : Interp} {I : Instance} (hρ : ρ.Sat S.preds) (hI : S.Conforms ρ I) {i : Nat} {P : String}
    {sig : PredSig} (hi : S.preds[i]? = some (P, sig)) {ts : List String}
    (hts : sig.Dom ts) :
    ρ.get i ts ↔ I.Active (Seg.inst ts (S.locate i)) := by
  obtain ⟨N, hN, h⟩ := observable_locCheck hS hi
  exact (locCheck_sound h hρ ((S.conforms_iff hN hρ I).mp hI) hi hts).1

/-- The components of a tuple in a predicate of an observable schema are nonempty strings. -/
theorem _root_.SchemaTypes.Surface.Schema.observe_nonempty {S : Schema} (hS : S.observable = true)
    {ρ : Interp} {I : Instance} (hρ : ρ.Sat S.preds) (hI : S.Conforms ρ I) {i : Nat} {P : String}
    {sig : PredSig} (hi : S.preds[i]? = some (P, sig)) {ts : List String} (hRts : ρ.get i ts) :
    ∀ t ∈ ts, t ≠ "" := by
  obtain ⟨N, hN, h⟩ := observable_locCheck hS hi
  have hresp := (hρ.get hi).2.1
  exact (locCheck_sound h hρ ((S.conforms_iff hN hρ I).mp hI) hi (hresp ts hRts).1).2 hRts

/-! ## Explaining failures -/

section Explain

/-- The name of the predicate `i`. -/
def predName (Δ : PCtx) (i : Nat) : String :=
  match Δ[i]? with
  | some (P, _) => P
  | none => s!"#{i}"

/-- A location, with the formals of the predicate for the components. -/
def showPath (formals : List String) (π : List Seg) : String :=
  let seg : Seg → String
    | .field l => "\"" ++ l ++ "\""
    | .comp m => formals.getD m s!"#{m}"
  let below (rest : List Seg) := if rest.isEmpty then "" else s!"({",".intercalate (rest.map seg)})"
  match π with
  | .field g :: rest => s!"^{g}{below rest}"
  | .comp m :: rest =>
    -- a global that is an optional field has its label as the name of its key (`exploreFams`)
    let g := formals.getD m ""
    if g.startsWith "\"" then s!"^{(g.drop 1).dropEnd 1}{below rest}" else below π
  | [] => "()"

/-- An application whose keys are components of the tuple, with the formals for the components. -/
def showApp (Δ : PCtx) (formals : List (String × StrSort)) (a : NApp) : String :=
  NTy.ppApp Δ.names (formals.map fun (x, c) => ⟨x, some c⟩) a

/-- Where a dictionary was written, if not in the body of the schema. -/
def writtenIn (src : List String) : String :=
  if src.isEmpty then "" else s!", written in type {".".intercalate src},"

/-- The prefix of `π` up to and including its `j`-th key. -/
def prefixToKey : List Seg → Nat → List Seg
  | [], _ => []
  | .field l :: π, j => .field l :: prefixToKey π j
  | .comp m :: _, 0 => [.comp m]
  | .comp m :: π, j + 1 => .comp m :: prefixToKey π j

/-- Why the template `π` does not locate the predicate `i`. -/
def explain (Δ : PCtx) (N : NTy) (i : Nat) (π : List Seg) : String :=
  match Δ[i]? with
  | some (P, sig) =>
    let n := sig.arity
    let formals := sig.formals.map Prod.fst
    let E := predApp i n :: sig.reqs.filterMap (resolveApp (formalEnv 0 n))
    match walk n sig.sorts [] N π with
    | some (lvs, Nf) =>
      let at_ (j : Nat) (lv : Level) := showPath formals (prefixToKey π j) ++ writtenIn lv.src
      let bad := (lvs.zipIdx.filterMap fun (lv, j) =>
        if lv.mode != .total then
          some s!"the dictionary at {at_ j lv} is a subset dictionary (written with `in`), so it \
            need not have an entry for every tuple of {P}"
        else if !(decide (lv.comp < n) && StrSort.le (sig.sorts.getD lv.comp .str) lv.sort) then
          some s!"the key sort of the dictionary at {at_ j lv} does not admit every value of \
            {formals.getD lv.comp "?"}"
        else if !lv.excl then
          some s!"the key sort of the dictionary at {at_ j lv} may admit a label of its node, or \
            a key of another key family of it, so data at the location need not belong to the \
            dictionary"
        else
          (lv.guards.find? (fun a => !E.contains a)).map fun a =>
            s!"the guard {showApp Δ sig.formals a} of the dictionary at {at_ j lv} does not follow \
              from {showApp Δ sig.formals (predApp i n)} and the requirements of {P}")
      match bad with
      | b :: _ => b
      | [] =>
        if !pop Nf then
          let src := (lvs.getLast?.map Level.src).getD []
          s!"the values of the dictionary at {showPath formals π}{writtenIn src} are not \
            populated, so an entry may store nothing"
        else "the location could not be checked"
    | none => "the location could not be checked"
  | none => "it is not a predicate"

/-- Why no dictionary can serve as the location of the predicate `i`. -/
def unlocated (Δ : PCtx) (N : NTy) (i : Nat) : String :=
  let P := predName Δ i
  let uses := (explore [] [] N).filterMap fun (path, names, gs, src) =>
    (gs.find? (·.pred == i)).map fun a => (path, names, a.args, src)
  match uses with
  | [] => s!"no dictionary is guarded by {P}"
  | (path, names, args, src) :: _ =>
    let loc := showPath names path ++ writtenIn src
    let keys := args.filterMap fun | .key ℓ => some ℓ | _ => none
    let missing := (List.range names.length).filter (!keys.contains ·)
    -- an identifier does not begin with a quotation mark, so such a name is a label (`exploreFams`)
    let optional := (missing.map (names.getD · "?")).find? (·.startsWith "\"")
    if let some l := optional then
      s!"the dictionary at {loc} is guarded by {P}, but it is below the optional field {l}, which \
        may be absent"
    else if missing.isEmpty then
      s!"the dictionary at {loc} is guarded by {P}, but not with distinct keys as its arguments"
    else
      s!"the dictionary at {loc} is guarded by {P}, but its location also depends on \
        {", ".intercalate (missing.map (names.getD · "?"))}, which {P} does not determine"

/-- The predicate `i` and its location, as in `CardId at ^customers(cust,"card",card)`. -/
def _root_.SchemaTypes.Surface.Schema.showLocation (S : Schema) (i : Nat) : String :=
  let formals := match S.preds[i]? with
    | some (_, sig) => sig.formals.map Prod.fst
    | none => []
  s!"{predName S.preds i} at {showPath formals (S.locate i)}"

/-- Check that `S` has a normal form and that every predicate of `S` is observable, explaining the
first that is not. -/
def observableCheck (S : Schema) : Except String Unit :=
  match S.normalize with
  | none => throw "the body of the schema could not be normalized"
  | some N =>
    (List.range S.preds.length).forM fun i => do
      unless locCheck S.preds N i (locateIn S.preds N i) do
        let reason := match candidates N i with
          | [] => unlocated S.preds N i
          | π :: _ => explain S.preds N i π
        throw s!"{predName S.preds i} is not observable: {reason}"

end Explain

end SchemaTypes.Surface.Obs
