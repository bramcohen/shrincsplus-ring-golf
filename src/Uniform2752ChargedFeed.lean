import Uniform2752ChargedNode
import Uniform2752Network

/-! Statement and proofs; built by the lead before landing.

The network feed of the charged node, the width link, and a `Network` assembled from charged nodes
over a full bottom.

What `Network.feed` asks (`Uniform2752.Reuse.Network`): for every oracle `o` and node `a`, if every
bottom node is `Full` at `o` and every earlier node `b < a` is `Full` at `o`, then `(node a).ready o`
(`Function.Injective (address (split o).1)`). For the charged node (`ChargedNode.chargedNode`)
`ready` does not depend on the predecessors at all: it is `chargedNode_ready`, from `hcouple` (`enc`
sends the keys to the pool slots, and `chargedSlot` is injective). So the feed is proved by dropping
both fullness hypotheses (`chargedFeed`). The predecessors' fullness is used elsewhere (the child
lists of the real join are the selected lists of the previous nodes), not for `ready`.

Width link. `Network.width` is a field of `Network`; the node type is
`Node Ω (width a) (localRate (width a) i (depth a))`. Taking `width a := (r a).pool.width` makes the
link `r.pool.width = Network.width a` hold by `rfl` (`chargedNetwork_width`), and
`Network.width_ok` follows from `hw : (r a).pool.width ≤ 120` and `Pool.wide : 119 ≤ width`
(`AddressMap.pool_width_cases`). So the link is built in rather than assumed.

Statements:
* `chargedFeed`: the exact `Network.feed` statement for a family of charged nodes, proved.
* `chargedNetwork bot ...`: a `Network i Ω ι` with `node a = chargedNode (r a) ...` for all
  255 indices, over any `Bottom` `bot`; `chargedNetwork_width`, `chargedNetwork_node` (`rfl`).
* `chargedNetwork_bottom_full`: no clash of the network gives `Bottom.full` of `bot`.
* `chargedNetwork_allFull`: `Network.allFull` for it (no clash and no `short` node give every
  charged node `Full`).
* `chargedNetwork_value_injective`: `Node.unique` for each charged node at a clash-free `o`.
* `fullChargedNetwork`: the same over `ChargedNode.fullBottom`, and `fullChargedNetwork_full`:
  no clash at the full-join node plus `fullBottom_full`.

A network has 255 nodes and one `Bottom`; "one charged node over a full bottom" is the case where
the family `r` is the given charged join at its depth. `Network` forces a family over `Fin 255`, so
the statements take one `Reads` per node.

Still open (named hypotheses, each a parameter): `hcouple` and `enc` (coupling of `enc` with
`address`; main has no map `γ → Fin count`), `hlow` (value side, only in the pool relation, not
used here), `split` for each node (equivalence of `Ω` with view and limbs), `hsel` for the full
bottom, `hn : r.n ≤ 9`, `hT`, `hw` for the full bottom and `hw` for the charged pools, `hroot`
(`depth root = 0`, so `Network.target` holds), `encode` (the embedding into `ι`, needed by
`Network`). The `Full` hypotheses of the predecessors of `Network.feed` are not needed. -/

namespace Uniform2752.ChargedFeed
set_option autoImplicit false
noncomputable section

open Uniform2752.ChargedNode

section Feed
variable {X Ω P γ : Type} [Fintype Ω] [pf : Fintype P] [pn : Nonempty P] [gf : Fintype γ]
  [gd : DecidableEq γ] {i : Fin 3}

/-- The `Network.feed` statement for a family of charged nodes, one per index `a : Fin 255` at
depth `depth a`. It takes no fullness hypothesis (the real feed hypotheses are not needed). -/
theorem chargedFeed (depth : Fin 255 → Fin 8)
    (r : ∀ a : Fin 255, Uniform2752.JoinTails.Reads X i (depth a))
    (split : ∀ a : Fin 255, Ω ≃ P × (γ → Uniform2752.Clash.Limb (r a).pool.width))
    (address : ∀ a : Fin 255, P → Fin (W i (depth a)) ⊕ Fin (W i (depth a)) → γ)
    (viewOf : ∀ a : Fin 255, P → (r a).pool.View)
    (enc : ∀ a : Fin 255, P → γ → Fin (r a).pool.count)
    (hcouple : ∀ (a : Fin 255) (o : Ω) (k : Fin (W i (depth a)) ⊕ Fin (W i (depth a))),
      enc a (split a o).1 (address a (split a o).1 k) = chargedSlot (r a) (viewOf a) (split a o).1 k)
    (o : Ω) (a : Fin 255) :
    Uniform2752.Reuse.Node.ready (chargedNode (r a) (split a) (address a)) o :=
  chargedNode_ready (r a) (split a) (address a) (viewOf a) (enc a) (hcouple a) o

end Feed

section Assemble
variable {X Ω P γ ι : Type} [Fintype Ω] [pf : Fintype P] [pn : Nonempty P] [gf : Fintype γ]
  [gd : DecidableEq γ] {i : Fin 3}

/-- A `Network` of charged nodes, one per index, over any bottom `bot`. `width a` is the pool width
of `r a`, so `Network.width a = (r a).pool.width` holds by `rfl`. -/
def chargedNetwork (bot : Uniform2752.Reuse.Bottom Ω) (depth : Fin 255 → Fin 8)
    (r : ∀ a : Fin 255, Uniform2752.JoinTails.Reads X i (depth a))
    (hw : ∀ a : Fin 255, (r a).pool.width ≤ 120)
    (split : ∀ a : Fin 255, Ω ≃ P × (γ → Uniform2752.Clash.Limb (r a).pool.width))
    (address : ∀ a : Fin 255, P → Fin (W i (depth a)) ⊕ Fin (W i (depth a)) → γ)
    (viewOf : ∀ a : Fin 255, P → (r a).pool.View)
    (enc : ∀ a : Fin 255, P → γ → Fin (r a).pool.count)
    (hcouple : ∀ (a : Fin 255) (o : Ω) (k : Fin (W i (depth a)) ⊕ Fin (W i (depth a))),
      enc a (split a o).1 (address a (split a o).1 k) = chargedSlot (r a) (viewOf a) (split a o).1 k)
    (root : Fin 255) (hroot : depth root = 0)
    (encode : (Fin (131 * 2 ^ (r root).pool.width) × Fin (131 * 2 ^ (r root).pool.width)) ↪ ι) :
    Uniform2752.Reuse.Network i Ω ι where
  width := fun a => (r a).pool.width
  width_ok := fun a => Uniform2752.AddressMap.pool_width_cases (r a).pool (hw a)
  depth := depth
  node := fun a => chargedNode (r a) (split a) (address a)
  bottom := bot
  feed := fun o a _ _ =>
    chargedFeed depth r split address viewOf enc hcouple o a
  root := root
  target := by
    show (Uniform2752.JoinTails.widths i).get (depth root).castSucc =
      (Uniform2752.JoinTails.widths i).get 0
    rw [hroot]
    rfl
  encode := encode

/-- The width link: node `a` of the network has the pool width of `r a`. -/
theorem chargedNetwork_width (bot : Uniform2752.Reuse.Bottom Ω) (depth : Fin 255 → Fin 8)
    (r : ∀ a : Fin 255, Uniform2752.JoinTails.Reads X i (depth a))
    (hw : ∀ a : Fin 255, (r a).pool.width ≤ 120)
    (split : ∀ a : Fin 255, Ω ≃ P × (γ → Uniform2752.Clash.Limb (r a).pool.width))
    (address : ∀ a : Fin 255, P → Fin (W i (depth a)) ⊕ Fin (W i (depth a)) → γ)
    (viewOf : ∀ a : Fin 255, P → (r a).pool.View)
    (enc : ∀ a : Fin 255, P → γ → Fin (r a).pool.count)
    (hcouple : ∀ (a : Fin 255) (o : Ω) (k : Fin (W i (depth a)) ⊕ Fin (W i (depth a))),
      enc a (split a o).1 (address a (split a o).1 k) = chargedSlot (r a) (viewOf a) (split a o).1 k)
    (root : Fin 255) (hroot : depth root = 0)
    (encode : (Fin (131 * 2 ^ (r root).pool.width) × Fin (131 * 2 ^ (r root).pool.width)) ↪ ι)
    (a : Fin 255) :
    (chargedNetwork bot depth r hw split address viewOf enc hcouple root hroot encode).width a =
      (r a).pool.width :=
  rfl

/-- Without a clash anywhere in the network, the bottom `bot` is `Full` (`Bottom.full`). -/
theorem chargedNetwork_bottom_full (bot : Uniform2752.Reuse.Bottom Ω) (depth : Fin 255 → Fin 8)
    (r : ∀ a : Fin 255, Uniform2752.JoinTails.Reads X i (depth a))
    (hw : ∀ a : Fin 255, (r a).pool.width ≤ 120)
    (split : ∀ a : Fin 255, Ω ≃ P × (γ → Uniform2752.Clash.Limb (r a).pool.width))
    (address : ∀ a : Fin 255, P → Fin (W i (depth a)) ⊕ Fin (W i (depth a)) → γ)
    (viewOf : ∀ a : Fin 255, P → (r a).pool.View)
    (enc : ∀ a : Fin 255, P → γ → Fin (r a).pool.count)
    (hcouple : ∀ (a : Fin 255) (o : Ω) (k : Fin (W i (depth a)) ⊕ Fin (W i (depth a))),
      enc a (split a o).1 (address a (split a o).1 k) = chargedSlot (r a) (viewOf a) (split a o).1 k)
    (root : Fin 255) (hroot : depth root = 0)
    (encode : (Fin (131 * 2 ^ (r root).pool.width) × Fin (131 * 2 ^ (r root).pool.width)) ↪ ι)
    (o : Ω)
    (c : ¬ (chargedNetwork bot depth r hw split address viewOf enc hcouple root hroot
      encode).clash o)
    (b : Fin bot.count) : Uniform2752.Reuse.Node.Full (bot.node b) o :=
  Uniform2752.Reuse.Bottom.full bot o
    (fun b' e => c (Or.inr ⟨b', Finset.mem_univ _, e⟩)) b

/-- `Network.allFull` for the charged network: no clash and no `short` charged node give every
charged node `Full`. -/
theorem chargedNetwork_allFull (bot : Uniform2752.Reuse.Bottom Ω) (depth : Fin 255 → Fin 8)
    (r : ∀ a : Fin 255, Uniform2752.JoinTails.Reads X i (depth a))
    (hw : ∀ a : Fin 255, (r a).pool.width ≤ 120)
    (split : ∀ a : Fin 255, Ω ≃ P × (γ → Uniform2752.Clash.Limb (r a).pool.width))
    (address : ∀ a : Fin 255, P → Fin (W i (depth a)) ⊕ Fin (W i (depth a)) → γ)
    (viewOf : ∀ a : Fin 255, P → (r a).pool.View)
    (enc : ∀ a : Fin 255, P → γ → Fin (r a).pool.count)
    (hcouple : ∀ (a : Fin 255) (o : Ω) (k : Fin (W i (depth a)) ⊕ Fin (W i (depth a))),
      enc a (split a o).1 (address a (split a o).1 k) = chargedSlot (r a) (viewOf a) (split a o).1 k)
    (root : Fin 255) (hroot : depth root = 0)
    (encode : (Fin (131 * 2 ^ (r root).pool.width) × Fin (131 * 2 ^ (r root).pool.width)) ↪ ι)
    (o : Ω)
    (c : ¬ (chargedNetwork bot depth r hw split address viewOf enc hcouple root hroot
      encode).clash o)
    (h : ∀ a : Fin 255, ¬ (chargedNode (r a) (split a) (address a)).short o)
    (a : Fin 255) :
    Uniform2752.Reuse.Node.Full (chargedNode (r a) (split a) (address a)) o :=
  Uniform2752.Reuse.Network.allFull
    (chargedNetwork bot depth r hw split address viewOf enc hcouple root hroot encode) o c h a

/-- `Node.unique` for each charged node of the network at a clash-free `o`. -/
theorem chargedNetwork_value_injective (depth : Fin 255 → Fin 8)
    (r : ∀ a : Fin 255, Uniform2752.JoinTails.Reads X i (depth a))
    (split : ∀ a : Fin 255, Ω ≃ P × (γ → Uniform2752.Clash.Limb (r a).pool.width))
    (address : ∀ a : Fin 255, P → Fin (W i (depth a)) ⊕ Fin (W i (depth a)) → γ)
    (viewOf : ∀ a : Fin 255, P → (r a).pool.View)
    (enc : ∀ a : Fin 255, P → γ → Fin (r a).pool.count)
    (hcouple : ∀ (a : Fin 255) (o : Ω) (k : Fin (W i (depth a)) ⊕ Fin (W i (depth a))),
      enc a (split a o).1 (address a (split a o).1 k) = chargedSlot (r a) (viewOf a) (split a o).1 k)
    (o : Ω) (a : Fin 255) (hc : ¬ (chargedNode (r a) (split a) (address a)).clash o) :
    Function.Injective ((chargedNode (r a) (split a) (address a)).value o) :=
  chargedNode_value_injective (r a) (split a) (address a) (viewOf a) (enc a) (hcouple a) o hc

end Assemble

section OverFull
variable {X Ω P γ ι : Type} [Fintype X] [DecidableEq X] [Fintype Ω] [pf : Fintype P]
  [pn : Nonempty P] [gf : Fintype γ] [gd : DecidableEq γ] {i : Fin 3}

/-- The charged network over the one-node full bottom `fullBottom r0 ...`. -/
def fullChargedNetwork (r0 : Uniform2752.LowClash.FullReads X) (T : ℕ)
    (split0 : Ω ≃ r0.pool.View × (Fin r0.pool.count → Uniform2752.Clash.Limb r0.pool.width))
    (hn : r0.n ≤ 9) (hT : T ≤ r0.n * r0.n) (hw0 : r0.pool.width ≤ 120)
    (hsel : ∀ p, Function.Injective (r0.seen p)) (depth : Fin 255 → Fin 8)
    (r : ∀ a : Fin 255, Uniform2752.JoinTails.Reads X i (depth a))
    (hw : ∀ a : Fin 255, (r a).pool.width ≤ 120)
    (split : ∀ a : Fin 255, Ω ≃ P × (γ → Uniform2752.Clash.Limb (r a).pool.width))
    (address : ∀ a : Fin 255, P → Fin (W i (depth a)) ⊕ Fin (W i (depth a)) → γ)
    (viewOf : ∀ a : Fin 255, P → (r a).pool.View)
    (enc : ∀ a : Fin 255, P → γ → Fin (r a).pool.count)
    (hcouple : ∀ (a : Fin 255) (o : Ω) (k : Fin (W i (depth a)) ⊕ Fin (W i (depth a))),
      enc a (split a o).1 (address a (split a o).1 k) = chargedSlot (r a) (viewOf a) (split a o).1 k)
    (root : Fin 255) (hroot : depth root = 0)
    (encode : (Fin (131 * 2 ^ (r root).pool.width) × Fin (131 * 2 ^ (r root).pool.width)) ↪ ι) :
    Uniform2752.Reuse.Network i Ω ι :=
  chargedNetwork (fullBottom r0 T split0 hn hT hw0 hsel) depth r hw split address viewOf enc
    hcouple root hroot encode

/-- Over the full bottom: with no clash at the network, the full-join node is `Full`
(`fullBottom_full`), and every charged node is `Full` when none is `short`. -/
theorem fullChargedNetwork_full (r0 : Uniform2752.LowClash.FullReads X) (T : ℕ)
    (split0 : Ω ≃ r0.pool.View × (Fin r0.pool.count → Uniform2752.Clash.Limb r0.pool.width))
    (hn : r0.n ≤ 9) (hT : T ≤ r0.n * r0.n) (hw0 : r0.pool.width ≤ 120)
    (hsel : ∀ p, Function.Injective (r0.seen p)) (depth : Fin 255 → Fin 8)
    (r : ∀ a : Fin 255, Uniform2752.JoinTails.Reads X i (depth a))
    (hw : ∀ a : Fin 255, (r a).pool.width ≤ 120)
    (split : ∀ a : Fin 255, Ω ≃ P × (γ → Uniform2752.Clash.Limb (r a).pool.width))
    (address : ∀ a : Fin 255, P → Fin (W i (depth a)) ⊕ Fin (W i (depth a)) → γ)
    (viewOf : ∀ a : Fin 255, P → (r a).pool.View)
    (enc : ∀ a : Fin 255, P → γ → Fin (r a).pool.count)
    (hcouple : ∀ (a : Fin 255) (o : Ω) (k : Fin (W i (depth a)) ⊕ Fin (W i (depth a))),
      enc a (split a o).1 (address a (split a o).1 k) = chargedSlot (r a) (viewOf a) (split a o).1 k)
    (root : Fin 255) (hroot : depth root = 0)
    (encode : (Fin (131 * 2 ^ (r root).pool.width) × Fin (131 * 2 ^ (r root).pool.width)) ↪ ι)
    (o : Ω)
    (c : ¬ (fullChargedNetwork r0 T split0 hn hT hw0 hsel depth r hw split address viewOf enc
      hcouple root hroot encode).clash o)
    (h : ∀ a : Fin 255, ¬ (chargedNode (r a) (split a) (address a)).short o) :
    Uniform2752.Reuse.Node.Full (fullNode r0 T split0 hn hT) o ∧
      ∀ a : Fin 255, Uniform2752.Reuse.Node.Full (chargedNode (r a) (split a) (address a)) o :=
  ⟨chargedNetwork_bottom_full (fullBottom r0 T split0 hn hT hw0 hsel) depth r hw split address
      viewOf enc hcouple root hroot encode o c ⟨0, by show 0 < 1; decide⟩,
    chargedNetwork_allFull (fullBottom r0 T split0 hn hT hw0 hsel) depth r hw split address
      viewOf enc hcouple root hroot encode o c h⟩

end OverFull

#print axioms chargedFeed
#print axioms chargedNetwork
#print axioms chargedNetwork_width
#print axioms chargedNetwork_bottom_full
#print axioms chargedNetwork_allFull
#print axioms chargedNetwork_value_injective
#print axioms fullChargedNetwork_full

end
end Uniform2752.ChargedFeed
