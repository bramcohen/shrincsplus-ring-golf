import Uniform2752AddressMap
import Uniform2752Reduced

/-! Statement and proofs; built by the lead before landing.

One `Uniform2752.Reuse.Node` built end to end from the pool of a charged join
`r : Uniform2752.JoinTails.Reads X i d`, and what `Node.unique` / `Bottom.full` give for it.

Construction `chargedNode r m T hm cost split address` (node width `l = r.pool.width`, child width
`W i d = widths i d.succ`):
* `exam := W + W`, `small` from `AddressMap.exam_small_widths` (with `two_widths_le`, `2 * W ≤ 21976`),
* `seen := AddressMap.seenOf address`, `covers := AddressMap.seenOf_covers address`,
* the node data `m T hm cost P γ split address` are the free data of the join (the cost bound is a
  property of the oracle, not of the pool).

Statements:
* `chargedSlot`, `chargedSlot_injective`: the slot map `slot (r.select (viewOf p))` is injective for
  every view (PROVED, from `AddressMap.slot_injective`; this discharges `hs`).
* `chargedNode_ready`: `Node.ready` from the coupling `hcouple` of `enc` with the slots.
* `chargedNode_value_injective`: `Node.unique` for this node (no clash gives injective values).
* `chargedNode_value_mod_pool`: the value of each child entry reduces to the pool low bits
  (`AddressMap.node_mod_pool`), given `hlow`.
* `chargedBottom`, `chargedBottom_full`: the one-node `Bottom` and `Bottom.full`: the node is `Full`.

Still open (named hypotheses, as in `Uniform2752AddressMap`): `enc` with `hcouple` (the node keys
`γ` land in the pool slots), and `hlow` (the oracle limb at a key has the pool low bits of its
slot; the value-side half of the same coupling). -/

namespace Uniform2752.ChargedNode
set_option autoImplicit false
noncomputable section

/-- The child width of a charged join. -/
abbrev W (i : Fin 3) (d : Fin 8) : ℕ := (Uniform2752.JoinTails.widths i).get d.succ

/-- All 24 child widths satisfy `2 * W ≤ 21976`. -/
theorem two_widths_le : ∀ i : Fin 3, ∀ d : Fin 8, 2 * W i d ≤ 21976 := by decide +kernel

section Build
variable {X Ω P γ : Type} [pf : Fintype P] [pn : Nonempty P] [gf : Fintype γ] [gd : DecidableEq γ]
  {i : Fin 3} {d : Fin 8} {price : ℝ}

/-- The node of a charged join `r`: width `r.pool.width`, `n = W i d`, `exam = n + n`. -/
def chargedNode (r : Uniform2752.JoinTails.Reads X i d) (m T : ℕ) (hm : 0 < m)
    (cost : Uniform2752.Residues.Failed r.pool.width m (W i d) T hm = price)
    (split : Ω ≃ P × (γ → Uniform2752.Clash.Limb r.pool.width))
    (address : P → Fin (W i d) ⊕ Fin (W i d) → γ) :
    Uniform2752.Reuse.Node Ω r.pool.width price where
  m := m
  n := W i d
  T := T
  hm := hm
  cost := cost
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

theorem chargedNode_exam (r : Uniform2752.JoinTails.Reads X i d) (m T : ℕ) (hm : 0 < m)
    (cost : Uniform2752.Residues.Failed r.pool.width m (W i d) T hm = price)
    (split : Ω ≃ P × (γ → Uniform2752.Clash.Limb r.pool.width))
    (address : P → Fin (W i d) ⊕ Fin (W i d) → γ) :
    (chargedNode r m T hm cost split address).exam ≤ 46340 :=
  (chargedNode r m T hm cost split address).small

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
  [gd : DecidableEq γ] {i : Fin 3} {d : Fin 8} {price : ℝ}

/-- `Node.ready` for the charged node. `viewOf` sends the node's `P` to the pool view; `enc` sends a
key to its pool slot; `hcouple` (OPEN, not derivable from main: no map `γ → Fin count`) says `enc`
sends the keys of `address` to `chargedSlot`. -/
theorem chargedNode_ready (r : Uniform2752.JoinTails.Reads X i d) (m T : ℕ) (hm : 0 < m)
    (cost : Uniform2752.Residues.Failed r.pool.width m (W i d) T hm = price)
    (split : Ω ≃ P × (γ → Uniform2752.Clash.Limb r.pool.width))
    (address : P → Fin (W i d) ⊕ Fin (W i d) → γ)
    (viewOf : P → r.pool.View) (enc : P → γ → Fin r.pool.count)
    (hcouple : ∀ (o : Ω) (k : Fin (W i d) ⊕ Fin (W i d)),
      enc (split o).1 (address (split o).1 k) = chargedSlot r viewOf (split o).1 k)
    (o : Ω) :
    Uniform2752.Reuse.Node.ready (chargedNode r m T hm cost split address) o :=
  Uniform2752.AddressMap.ready_of_slot (chargedNode r m T hm cost split address)
    (chargedSlot r viewOf) (chargedSlot_injective r viewOf) enc hcouple o

/-- What `Node.unique` gives: with no clash at `o`, the child values of the charged node are
injective. Uses `covers` and `small` of the node (built above), `ready` from `hcouple`. -/
theorem chargedNode_value_injective (r : Uniform2752.JoinTails.Reads X i d) (m T : ℕ)
    (hm : 0 < m)
    (cost : Uniform2752.Residues.Failed r.pool.width m (W i d) T hm = price)
    (split : Ω ≃ P × (γ → Uniform2752.Clash.Limb r.pool.width))
    (address : P → Fin (W i d) ⊕ Fin (W i d) → γ)
    (viewOf : P → r.pool.View) (enc : P → γ → Fin r.pool.count)
    (hcouple : ∀ (o : Ω) (k : Fin (W i d) ⊕ Fin (W i d)),
      enc (split o).1 (address (split o).1 k) = chargedSlot r viewOf (split o).1 k)
    (o : Ω) (hc : ¬ (chargedNode r m T hm cost split address).clash o) :
    Function.Injective ((chargedNode r m T hm cost split address).value o) :=
  Uniform2752.Reuse.Node.unique (chargedNode r m T hm cost split address) o
    (chargedNode_ready r m T hm cost split address viewOf enc hcouple o) hc

/-- The pool relation: the value of each child entry reduces to the pool low bits at its slot.
`hlow` (OPEN) is the value-side coupling: the low component of the oracle limb at a key is the
pool low value (of table `g`) at the slot of that key. -/
theorem chargedNode_value_mod_pool (r : Uniform2752.JoinTails.Reads X i d) (m T : ℕ)
    (hm : 0 < m)
    (cost : Uniform2752.Residues.Failed r.pool.width m (W i d) T hm = price)
    (split : Ω ≃ P × (γ → Uniform2752.Clash.Limb r.pool.width))
    (address : P → Fin (W i d) ⊕ Fin (W i d) → γ)
    (enc : P → γ → Fin r.pool.count) (g : X → BitVec 256) (o : Ω)
    (hlow : ∀ y : γ, Uniform2752.AddressMap.lowOfLimb
      (rfl : r.pool.width = r.pool.width) ((split o).2 y) =
        r.pool.low g (enc (split o).1 y))
    (k : Fin (W i d) ⊕ Fin (W i d)) :
    ((chargedNode r m T hm cost split address).value o k).val % 2 ^ r.pool.width =
      (r.pool.low g (enc (split o).1 (address (split o).1 k))).val :=
  Uniform2752.AddressMap.node_mod_pool r.pool rfl ((split o).2 (address (split o).1 k)) g
    (enc (split o).1 (address (split o).1 k)) (hlow _)

/-- The one-node bottom (price `0`, `m = 1`, `T ≤ n * n`, pool width `≤ 120`). `Bottom.feed` for
the single node `0` has no predecessor, so it is `ready` for every `o`. -/
def chargedBottom (r : Uniform2752.JoinTails.Reads X i d) (m T : ℕ) (hm : 0 < m)
    (cost : Uniform2752.Residues.Failed r.pool.width m (W i d) T hm = (0 : ℝ))
    (split : Ω ≃ P × (γ → Uniform2752.Clash.Limb r.pool.width))
    (address : P → Fin (W i d) ⊕ Fin (W i d) → γ)
    (hm1 : m = 1) (hT : T ≤ W i d * W i d) (hw : r.pool.width ≤ 120)
    (viewOf : P → r.pool.View) (enc : P → γ → Fin r.pool.count)
    (hcouple : ∀ (o : Ω) (k : Fin (W i d) ⊕ Fin (W i d)),
      enc (split o).1 (address (split o).1 k) = chargedSlot r viewOf (split o).1 k) :
    Uniform2752.Reuse.Bottom Ω where
  count := 1
  size := by norm_num
  width := fun _ => r.pool.width
  width_ok := fun _ => Uniform2752.AddressMap.pool_width_cases r.pool hw
  node := fun _ => chargedNode r m T hm cost split address
  unit := fun _ => hm1
  enough := fun _ => hT
  feed := fun o _ _ => chargedNode_ready r m T hm cost split address viewOf enc hcouple o

/-- What `Bottom.full` gives: with no clash at `o`, the charged node is `Full`
(`selected` has no duplicates and length `T`). -/
theorem chargedBottom_full (r : Uniform2752.JoinTails.Reads X i d) (m T : ℕ) (hm : 0 < m)
    (cost : Uniform2752.Residues.Failed r.pool.width m (W i d) T hm = (0 : ℝ))
    (split : Ω ≃ P × (γ → Uniform2752.Clash.Limb r.pool.width))
    (address : P → Fin (W i d) ⊕ Fin (W i d) → γ)
    (hm1 : m = 1) (hT : T ≤ W i d * W i d) (hw : r.pool.width ≤ 120)
    (viewOf : P → r.pool.View) (enc : P → γ → Fin r.pool.count)
    (hcouple : ∀ (o : Ω) (k : Fin (W i d) ⊕ Fin (W i d)),
      enc (split o).1 (address (split o).1 k) = chargedSlot r viewOf (split o).1 k)
    (o : Ω) (hc : ¬ (chargedNode r m T hm cost split address).clash o) :
    Uniform2752.Reuse.Node.Full (chargedNode r m T hm cost split address) o :=
  Uniform2752.Reuse.Bottom.full
    (chargedBottom r m T hm cost split address hm1 hT hw viewOf enc hcouple) o
    (fun _ => hc) ⟨0, by show 0 < 1; decide⟩

end Facts

#print axioms two_widths_le
#print axioms chargedSlot_injective
#print axioms chargedNode_ready
#print axioms chargedNode_value_injective
#print axioms chargedNode_value_mod_pool
#print axioms chargedBottom_full

end
end Uniform2752.ChargedNode
