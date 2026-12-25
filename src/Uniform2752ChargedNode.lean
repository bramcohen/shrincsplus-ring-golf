import Uniform2752AddressMap
import Uniform2752ListBudget
import Uniform2752Reduced

/-! Statement and proofs; built by the lead before landing.

Two `Uniform2752.Reuse.Node`s built end to end from pools, one for each regime of
`Uniform2752.Reuse.Network`:

* the CHARGED node `chargedNode r split address` of a charged join `r : JoinTails.Reads X i d`:
  a NON-bottom node (`m = moduli i d`, which is `> 1`), of the exact price
  `localRate r.pool.width i d` of `Network.node`. Nothing about the cost is a hypothesis: `m`, `n`,
  `T` are `(moduli i).get d`, `W i d = (widths i).get d.succ`, `(widths i).get d.castSucc`, and
  `cost` is `rfl` (`localRate` is `Failed` at exactly these arguments). It is never fed to
  `Bottom` or `Bottom.full` (those need `m = 1`, price `0`);
* the FREE full-join node `fullNode r T split hn hT` of `r : LowClash.FullReads X` (the free full
  joins of the plan, child width `r.n ≤ 9`) and `fullBottom`, a one-node `Bottom` of price `0`,
  `m = 1`, whose cost is `Network.autoCost` (`Failed l 1 n T = 0` from `T ≤ n * n`).

What the file uses of `FullReads`: `pool` (width, count, view), `n`, and `seen` (the address map,
through `hsel`). `fullMap r g = r.seen (r.pool.view g)` is the same map read at the view of the
table `g` (`fullMap_eq`). `positionalSeen` is the way to discharge `hsel` (`hsel_of_positional`).

Statements:
* `T_le_sq`, `two_widths_le`: for all 24 `(i, d)`, `widths i d.castSucc ≤ W i d * W i d` and
  `2 * W i d ≤ 21976` (both by `decide +kernel`). `T_le_sq` is the `autoCost` condition; it is not
  consumed by the charged node (`m > 1`, so `autoCost` does not apply), only by `fullBottom` in the
  form `hT` for the full joins, where it is a hypothesis.
* `chargedSlot`, `chargedSlot_injective` (PROVED, from `AddressMap.slot_injective`).
* `chargedNode_ready`: `Node.ready` from `hcouple`. `hcouple` (`enc` sends the keys to the slots)
  is the injectivity of `Node.address` restated: since `chargedSlot` is injective, `hcouple`
  implies `Injective (address (split o).1)` (that is how `chargedNode_ready` is proved), and it is
  needed for no other purpose. It stays a hypothesis because main has no map `γ → Fin count`.
* `chargedNode_value_injective`: `Node.unique` for the charged node (no clash gives injective
  values), without `Bottom.full`.
* `chargedNode_value_mod_pool`: child entry values reduce to the pool low bits, given `hlow`.
* `side`, `side_injective`, `fullNode`, `fullNode_ready` (from `hsel` alone, with `γ = Fin count`
  so no coupling is needed), `fullBottom`, `fullBottom_full`.

Still open (named hypotheses): `hcouple` with `enc`, `hlow` (value-side coupling), `split` for both
nodes (the equivalence of the sample space `Ω` with view and limbs; no instance on main), `hsel`
(`FullReads.seen` is a free field; discharged by `hsel_of_positional` if the real `seen` is
positional), and for `fullBottom` also `hn : r.n ≤ 9` (`AddressMap.full_width_le`), `hT : T ≤ n * n`
and `hw : pool.width ≤ 120`. Not here: the `Network.feed` of the charged node (needs the predecessors
`Full`) and the identification of `r.pool.width` with `Network.width a`. -/

namespace Uniform2752.ChargedNode
set_option autoImplicit false
noncomputable section

/-- The child width of a charged join. -/
abbrev W (i : Fin 3) (d : Fin 8) : ℕ := (Uniform2752.JoinTails.widths i).get d.succ

/-- All 24 child widths satisfy `2 * W ≤ 21976`. -/
theorem two_widths_le : ∀ i : Fin 3, ∀ d : Fin 8, 2 * W i d ≤ 21976 := by decide +kernel

/-- At all 24 `(i, d)`: the target `T` of the join is at most `W * W` (the `Network.autoCost`
condition if `m` were `1`). -/
theorem T_le_sq : ∀ i : Fin 3, ∀ d : Fin 8,
    (Uniform2752.JoinTails.widths i).get d.castSucc ≤ W i d * W i d := by decide +kernel

section Build
variable {X Ω P γ : Type} [pf : Fintype P] [pn : Nonempty P] [gf : Fintype γ] [gd : DecidableEq γ]
  {i : Fin 3} {d : Fin 8}

/-- The non-bottom node of a charged join `r`: width `r.pool.width`, `m = moduli i d`,
`n = W i d`, `T = widths i d.castSucc`, price `localRate r.pool.width i d`, `exam = n + n`. -/
def chargedNode (r : Uniform2752.JoinTails.Reads X i d)
    (split : Ω ≃ P × (γ → Uniform2752.Clash.Limb r.pool.width))
    (address : P → Fin (W i d) ⊕ Fin (W i d) → γ) :
    Uniform2752.Reuse.Node Ω r.pool.width (Uniform2752.Reuse.localRate r.pool.width i d) where
  m := (Uniform2752.JoinTails.moduli i).get d
  n := W i d
  T := (Uniform2752.JoinTails.widths i).get d.castSucc
  hm := Uniform2752.Residues.modulus_pos' i d
  cost := rfl
  P := P
  γ := γ
  pf := pf
  pn := pn
  gf := gf
  gd := gd
  split := split
  address := address
  exam := W i d + W i d
  small := Uniform2752.AddressMap.exam_small_widths i d (two_widths_le i d)
  seen := Uniform2752.AddressMap.seenOf address
  covers := Uniform2752.AddressMap.seenOf_covers address

theorem chargedNode_exam (r : Uniform2752.JoinTails.Reads X i d)
    (split : Ω ≃ P × (γ → Uniform2752.Clash.Limb r.pool.width))
    (address : P → Fin (W i d) ⊕ Fin (W i d) → γ) :
    (chargedNode r split address).exam ≤ 46340 :=
  (chargedNode r split address).small

/-- The slot map of the node: the injective slot map of the list selected at the view of `p`. -/
def chargedSlot (r : Uniform2752.JoinTails.Reads X i d) (viewOf : P → r.pool.View) (p : P) :
    Fin (W i d) ⊕ Fin (W i d) → Fin r.pool.count :=
  Uniform2752.AddressMap.slot (x := r.select (viewOf p))

theorem chargedSlot_injective (r : Uniform2752.JoinTails.Reads X i d) (viewOf : P → r.pool.View)
    (p : P) : Function.Injective (chargedSlot r viewOf p) :=
  Uniform2752.AddressMap.slot_injective (x := r.select (viewOf p))

end Build

section Facts
variable {X Ω P γ : Type} [Fintype Ω] [pf : Fintype P] [pn : Nonempty P] [gf : Fintype γ]
  [gd : DecidableEq γ] {i : Fin 3} {d : Fin 8}

/-- `Node.ready` for the charged node. `viewOf` sends the node's `P` to the pool view; `enc` sends a
key to its pool slot. `hcouple` (OPEN, not derivable from main: no map `γ → Fin count`) says `enc`
sends the keys of `address` to `chargedSlot`. It is the injectivity of `address` restated: it
implies `Injective (address (split o).1)` because `chargedSlot` is injective, and that is all it is
used for. -/
theorem chargedNode_ready (r : Uniform2752.JoinTails.Reads X i d)
    (split : Ω ≃ P × (γ → Uniform2752.Clash.Limb r.pool.width))
    (address : P → Fin (W i d) ⊕ Fin (W i d) → γ)
    (viewOf : P → r.pool.View) (enc : P → γ → Fin r.pool.count)
    (hcouple : ∀ (o : Ω) (k : Fin (W i d) ⊕ Fin (W i d)),
      enc (split o).1 (address (split o).1 k) = chargedSlot r viewOf (split o).1 k)
    (o : Ω) :
    Uniform2752.Reuse.Node.ready (chargedNode r split address) o :=
  Uniform2752.AddressMap.ready_of_slot (chargedNode r split address)
    (chargedSlot r viewOf) (chargedSlot_injective r viewOf) enc hcouple o

/-- What `Node.unique` gives: with no clash at `o`, the child values of the charged node are
injective. Uses `covers` and `small` of the node (built above) and `ready` from `hcouple`. The node
is not a bottom node, so no `Bottom.full` is involved. -/
theorem chargedNode_value_injective (r : Uniform2752.JoinTails.Reads X i d)
    (split : Ω ≃ P × (γ → Uniform2752.Clash.Limb r.pool.width))
    (address : P → Fin (W i d) ⊕ Fin (W i d) → γ)
    (viewOf : P → r.pool.View) (enc : P → γ → Fin r.pool.count)
    (hcouple : ∀ (o : Ω) (k : Fin (W i d) ⊕ Fin (W i d)),
      enc (split o).1 (address (split o).1 k) = chargedSlot r viewOf (split o).1 k)
    (o : Ω) (hc : ¬ (chargedNode r split address).clash o) :
    Function.Injective ((chargedNode r split address).value o) :=
  Uniform2752.Reuse.Node.unique (chargedNode r split address) o
    (chargedNode_ready r split address viewOf enc hcouple o) hc

/-- The pool relation: the value of each child entry reduces to the pool low bits at its slot.
`hlow` (OPEN) is the value-side coupling: the low component of the oracle limb at a key is the
pool low value (of table `g`) at the slot of that key. -/
theorem chargedNode_value_mod_pool (r : Uniform2752.JoinTails.Reads X i d)
    (split : Ω ≃ P × (γ → Uniform2752.Clash.Limb r.pool.width))
    (address : P → Fin (W i d) ⊕ Fin (W i d) → γ)
    (enc : P → γ → Fin r.pool.count) (g : X → BitVec 256) (o : Ω)
    (hlow : ∀ y : γ, Uniform2752.AddressMap.lowOfLimb
      (rfl : r.pool.width = r.pool.width) ((split o).2 y) =
        r.pool.low g (enc (split o).1 y))
    (k : Fin (W i d) ⊕ Fin (W i d)) :
    ((chargedNode r split address).value o k).val % 2 ^ r.pool.width =
      (r.pool.low g (enc (split o).1 (address (split o).1 k))).val :=
  Uniform2752.AddressMap.node_mod_pool r.pool rfl ((split o).2 (address (split o).1 k)) g
    (enc (split o).1 (address (split o).1 k)) (hlow _)

end Facts

section FullJoin
variable {X Ω : Type} [Fintype X] [DecidableEq X]

/-- The `(side, position)` index of a child entry of a full join. -/
def side {n : ℕ} : Fin n ⊕ Fin n → Fin 2 × Fin n
  | Sum.inl j => (⟨0, by decide⟩, j)
  | Sum.inr j => (⟨1, by decide⟩, j)

theorem side_injective (n : ℕ) : Function.Injective (side (n := n)) := by
  rintro (a | a) (b | b) h
  · have h' : ((⟨0, by decide⟩ : Fin 2), a) = ((⟨0, by decide⟩ : Fin 2), b) := h
    exact congrArg Sum.inl (Prod.mk.inj h').2
  · have h' : ((⟨0, by decide⟩ : Fin 2), a) = ((⟨1, by decide⟩ : Fin 2), b) := h
    exact absurd (congrArg Fin.val (Prod.mk.inj h').1) (by decide)
  · have h' : ((⟨1, by decide⟩ : Fin 2), a) = ((⟨0, by decide⟩ : Fin 2), b) := h
    exact absurd (congrArg Fin.val (Prod.mk.inj h').1) (by decide)
  · have h' : ((⟨1, by decide⟩ : Fin 2), a) = ((⟨1, by decide⟩ : Fin 2), b) := h
    exact congrArg Sum.inr (Prod.mk.inj h').2

/-- `hsel` holds when `seen` is the positional selection (`AddressMap.positionalSeen`). -/
theorem hsel_of_positional (r : Uniform2752.LowClash.FullReads X) (h2 : 2 * r.n ≤ r.pool.count)
    (hseen : r.seen = Uniform2752.AddressMap.positionalSeen r.pool r.n h2) :
    ∀ p, Function.Injective (r.seen p) := by
  intro p
  rw [hseen]
  exact Uniform2752.AddressMap.positionalSeen_injective r.pool r.n h2 p

/-- The node of a free full join: `m = 1`, price `0` (cost from `Network.autoCost`), keys
`γ = Fin count` (the slots themselves), `address p = seen p ∘ side`, `exam = n + n`. -/
def fullNode (r : Uniform2752.LowClash.FullReads X) (T : ℕ)
    (split : Ω ≃ r.pool.View × (Fin r.pool.count → Uniform2752.Clash.Limb r.pool.width))
    (hn : r.n ≤ 9) (hT : T ≤ r.n * r.n) :
    Uniform2752.Reuse.Node Ω r.pool.width 0 where
  m := 1
  n := r.n
  T := T
  hm := Nat.one_pos
  cost := Uniform2752.Reuse.autoCost r.pool.width r.n T hT
  P := r.pool.View
  γ := Fin r.pool.count
  pf := by classical exact inferInstance
  pn := ⟨(r.pool.split (fun _ => 0)).1⟩
  gf := inferInstance
  gd := inferInstance
  split := split
  address := fun p k => r.seen p (side k)
  exam := r.n + r.n
  small := by omega
  seen := Uniform2752.AddressMap.seenOf (fun p k => r.seen p (side k))
  covers := Uniform2752.AddressMap.seenOf_covers (fun p k => r.seen p (side k))

/-- The address map of `fullMap` is the node address at the view of `g`. -/
theorem fullMap_eq (r : Uniform2752.LowClash.FullReads X) (T : ℕ)
    (split : Ω ≃ r.pool.View × (Fin r.pool.count → Uniform2752.Clash.Limb r.pool.width))
    (hn : r.n ≤ 9) (hT : T ≤ r.n * r.n) (g : X → BitVec 256) (k : Fin r.n ⊕ Fin r.n) :
    (fullNode r T split hn hT).address (r.pool.view g) k =
      Uniform2752.AddressMap.fullMap (r := r) (g := g) (side k) :=
  rfl

variable [Fintype Ω]

/-- `Node.ready` of a full join: from `hsel` alone (no coupling). -/
theorem fullNode_ready (r : Uniform2752.LowClash.FullReads X) (T : ℕ)
    (split : Ω ≃ r.pool.View × (Fin r.pool.count → Uniform2752.Clash.Limb r.pool.width))
    (hn : r.n ≤ 9) (hT : T ≤ r.n * r.n)
    (hsel : ∀ p, Function.Injective (r.seen p)) (o : Ω) :
    Uniform2752.Reuse.Node.ready (fullNode r T split hn hT) o :=
  (hsel _).comp (side_injective r.n)

/-- The one-node bottom of a free full join: price `0`, `m = 1`, `T ≤ n * n`, pool width `≤ 120`.
`Bottom.feed` for the single node `0` has no predecessor, so it is `ready` for every `o`. -/
def fullBottom (r : Uniform2752.LowClash.FullReads X) (T : ℕ)
    (split : Ω ≃ r.pool.View × (Fin r.pool.count → Uniform2752.Clash.Limb r.pool.width))
    (hn : r.n ≤ 9) (hT : T ≤ r.n * r.n) (hw : r.pool.width ≤ 120)
    (hsel : ∀ p, Function.Injective (r.seen p)) :
    Uniform2752.Reuse.Bottom Ω where
  count := 1
  size := by norm_num
  width := fun _ => r.pool.width
  width_ok := fun _ => Uniform2752.AddressMap.pool_width_cases r.pool hw
  node := fun _ => fullNode r T split hn hT
  unit := fun _ => rfl
  enough := fun _ => hT
  feed := fun o _ _ => fullNode_ready r T split hn hT hsel o

/-- What `Bottom.full` gives: with no clash at `o`, the full-join node is `Full`
(`selected` has no duplicates and length `T`). -/
theorem fullBottom_full (r : Uniform2752.LowClash.FullReads X) (T : ℕ)
    (split : Ω ≃ r.pool.View × (Fin r.pool.count → Uniform2752.Clash.Limb r.pool.width))
    (hn : r.n ≤ 9) (hT : T ≤ r.n * r.n) (hw : r.pool.width ≤ 120)
    (hsel : ∀ p, Function.Injective (r.seen p))
    (o : Ω) (hc : ¬ (fullNode r T split hn hT).clash o) :
    Uniform2752.Reuse.Node.Full (fullNode r T split hn hT) o :=
  Uniform2752.Reuse.Bottom.full (fullBottom r T split hn hT hw hsel) o
    (fun _ => hc) ⟨0, by show 0 < 1; decide⟩

end FullJoin

#print axioms two_widths_le
#print axioms T_le_sq
#print axioms chargedSlot_injective
#print axioms chargedNode_ready
#print axioms chargedNode_value_injective
#print axioms chargedNode_value_mod_pool
#print axioms side_injective
#print axioms hsel_of_positional
#print axioms fullMap_eq
#print axioms fullNode_ready
#print axioms fullBottom_full

end
end Uniform2752.ChargedNode
