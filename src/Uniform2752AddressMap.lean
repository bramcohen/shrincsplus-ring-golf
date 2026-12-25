import Uniform2752AnswerJoins
import Uniform2752FullBuild
import Uniform2752LevelsPlan
import Uniform2752Network

/-! Statement and proofs; built by the lead before landing. STEP 2: the address map of the joins of `plan lw hlw i`
into the table pool `Uniform2752.Pool.addr : Fin count ↪ X`.

What the pool IS (`Uniform2752.Pool X`: `width`, `count`, `addr : Fin count ↪ X`).
`addr a` is a query of the common table `g : X → BitVec 256`; `a : Fin count` is the SLOT of that
query in the join. A join reads the slots of its two child lists; the list entry at position `s` of
a child sits at the slot `slot s`, and its value is read from the answer `g (addr (slot s))`.
* Leaf join (flag `true` in `FullFacts.fulls`, both children leaves, child width `n` = 8 or 3 or 9):
  `pool.width = LeafAnswer.width t` for a leaf layer `t` (120 for layers 0, 3, 119 for 1, 2),
  `pool.count ≥ 2 * n`, slot `a` denotes the leaf query `addr a`; its node is
  `LeafAnswer.node t (g (addr a))`, whose value is `low_width + residue * 2^width` with
  `residue = word2 mod 131`, so `node % 2^width = pool.low g a` (`FullReads.packed_leaf`).
* Parent join (flag `false`, or a charged join `Reads X i d`): children are joins, `pool.width ≤ 120`
  (and `≥ 119` by `Pool.wide`), `pool.count ≥ 2 * n` with `n` the child width
  (`widths i d.succ` for a charged join, `≤ 9` for a full join, `FullFacts.fulls_n_le`);
  slot `a` denotes the query `addr a` of the parent hash of one child output; its node is
  `PathMerge.parent (g (addr a))`, value `low120 + (word2 mod 131) * 2^120`
  (`PathMerge.parent_value`), so `node % 2^width = pool.low g a` (`FullReads.packed_parent`).

Statements:
* `slot`, `slot_injective`: for a charged join, `Fixed i d a` (the two disjoint selected sets of size
  `widths i d.succ` in `Fin a`) gives an injective slot map `Fin w ⊕ Fin w → Fin a`.
* `chargedMap`, `chargedMap_injective`, `chargedMap_lt`: the same for `Reads X i d`, depending on
  the table only through `pool.view g` (as `select` does).
* `fullMap`, `fullMap_lt`, `fullMap_injective` (hypothesis `hsel`), `positionalSeen`: full joins.
* `ready_of_slot` (REPAIRED, `slot'` and `enc` indexed by the view `p : j.P`, `hs : ∀ p, Injective (slot' p)`),
  `ready_of_slot_at` (the same at one `o`), `value_injective_of_slot` (via `Node.unique`): the node's
  `Node.address` is injective (`Node.ready`) as soon as the slot map is injective and `enc`
  (hypothesis `hcouple`) sends the node's keys to the slots.
* `feed_of_slot`, `bottom_feed_of_slot`: the conditional form of `Bottom.feed` / `Network.feed`:
  `ready o` given a predecessor hypothesis `Pre o a` (the predecessors are `Full`).
* `exam_small`, `exam_small_widths`, `seenOf`, `seenOf_covers`: the `exam ≤ 46340` and `covers`
  fields (used by `Node.unique`) for a node built from a pool (`2 * widths i d.succ ≤ 21976`).
* `lowOfLimb`, `resliceEquiv`, `limb_mod`, `limb_mod_pool`, `node_mod_pool`, `pool_width_cases`:
  re-slicing between `Limb l` (`Node.split`) and `Fin (2^width)` (`Pool.split`) for `l = pool.width`.
* `fullMap_injective` and `plan_full_slots_le` are RESTATEMENTS (of `hsel` and `plan_leaf_flags`).
* `tip_address_*`: for a join of two tips (leaf join), `Source.address` is the identity, so its
  injectivity needs no hypothesis.

Not constructible from main, kept as the named hypotheses `hcouple` (and `enc`) and `hsel`:
`Node.address` lands in the node keys `j.γ` (child list entries, by content), the pool in the
table `X` (by slot); main has no map `γ → Fin count` (the coupling of the oracle `h : γ → Limb`
with `g (addr _)`), and `FullReads.seen` is a free field. -/

namespace Uniform2752.AddressMap
set_option autoImplicit false
noncomputable section

section Charged
variable {i : Fin 3} {d : Fin 8} {a : ℕ}

/-- Slot of the `j`-th selected child, left child list then right child list. -/
def slot (x : Uniform2752.JoinTails.Fixed i d a) :
    Fin ((Uniform2752.JoinTails.widths i).get d.succ) ⊕
      Fin ((Uniform2752.JoinTails.widths i).get d.succ) → Fin a
  | Sum.inl j => (x.left.orderEmbOfFin x.left_size) j
  | Sum.inr j => (x.right.orderEmbOfFin x.right_size) j

theorem slot_injective (x : Uniform2752.JoinTails.Fixed i d a) :
    Function.Injective (slot (x := x)) := by
  rintro (s | s) (t | t) h
  · have h' : (x.left.orderEmbOfFin x.left_size) s = (x.left.orderEmbOfFin x.left_size) t := h
    exact congrArg Sum.inl ((x.left.orderEmbOfFin x.left_size).injective h')
  · have h' : (x.left.orderEmbOfFin x.left_size) s = (x.right.orderEmbOfFin x.right_size) t := h
    exact False.elim (Finset.disjoint_left.mp x.disjoint
      (Finset.orderEmbOfFin_mem x.left x.left_size s)
      (h' ▸ Finset.orderEmbOfFin_mem x.right x.right_size t))
  · have h' : (x.right.orderEmbOfFin x.right_size) s = (x.left.orderEmbOfFin x.left_size) t := h
    exact False.elim (Finset.disjoint_left.mp x.disjoint
      (Finset.orderEmbOfFin_mem x.left x.left_size t)
      (h' ▸ Finset.orderEmbOfFin_mem x.right x.right_size s))
  · have h' : (x.right.orderEmbOfFin x.right_size) s = (x.right.orderEmbOfFin x.right_size) t := h
    exact congrArg Sum.inr ((x.right.orderEmbOfFin x.right_size).injective h')

/-- A charged join has room for both child lists: `2 * widths i d.succ ≤ a`. -/
theorem two_width_le (x : Uniform2752.JoinTails.Fixed i d a) :
    (Uniform2752.JoinTails.widths i).get d.succ + (Uniform2752.JoinTails.widths i).get d.succ ≤ a := by
  have h := Fintype.card_le_of_injective (slot (x := x)) (slot_injective (x := x))
  simpa [Fintype.card_sum, Fintype.card_fin] using h

end Charged

section Reads
variable {X : Type} {i : Fin 3} {d : Fin 8}

/-- The address map of a charged join `r`: child list slot to pool slot, determined by the view. -/
def chargedMap (r : Uniform2752.JoinTails.Reads X i d) (g : X → BitVec 256) :
    Fin ((Uniform2752.JoinTails.widths i).get d.succ) ⊕
      Fin ((Uniform2752.JoinTails.widths i).get d.succ) → Fin r.pool.count :=
  slot (x := r.select (r.pool.view g))

theorem chargedMap_injective (r : Uniform2752.JoinTails.Reads X i d) (g : X → BitVec 256) :
    Function.Injective (chargedMap (r := r) (g := g)) :=
  slot_injective (x := r.select (r.pool.view g))

theorem chargedMap_lt (r : Uniform2752.JoinTails.Reads X i d) (g : X → BitVec 256)
    (s : Fin ((Uniform2752.JoinTails.widths i).get d.succ) ⊕
      Fin ((Uniform2752.JoinTails.widths i).get d.succ)) :
    (chargedMap (r := r) (g := g) s).val < r.pool.count :=
  (chargedMap (r := r) (g := g) s).isLt

/-- The table query read for each child entry; injective, so the `2 * w` reads are distinct. -/
def chargedQuery (r : Uniform2752.JoinTails.Reads X i d) (g : X → BitVec 256) :
    Fin ((Uniform2752.JoinTails.widths i).get d.succ) ⊕
      Fin ((Uniform2752.JoinTails.widths i).get d.succ) → X :=
  fun s => r.pool.addr (chargedMap (r := r) (g := g) s)

theorem chargedQuery_injective (r : Uniform2752.JoinTails.Reads X i d) (g : X → BitVec 256) :
    Function.Injective (chargedQuery (r := r) (g := g)) :=
  fun _ _ e => chargedMap_injective (r := r) (g := g) (r.pool.addr.injective e)

end Reads

section Full
variable {X : Type}

/-- The address map of a full join: slot of the `(side, position)` child entry. -/
def fullMap (r : Uniform2752.LowClash.FullReads X) (g : X → BitVec 256) :
    Fin 2 × Fin r.n → Fin r.pool.count :=
  r.seen (r.pool.view g)

theorem fullMap_lt (r : Uniform2752.LowClash.FullReads X) (g : X → BitVec 256)
    (s : Fin 2 × Fin r.n) : (fullMap (r := r) (g := g) s).val < r.pool.count :=
  (fullMap (r := r) (g := g) s).isLt

/-- RESTATEMENT of `hsel` (no consumer on main). Injectivity of a full join: `FullReads.seen` is a free field, so it is a hypothesis `hsel`. -/
theorem fullMap_injective (r : Uniform2752.LowClash.FullReads X) (g : X → BitVec 256)
    (hsel : Function.Injective (r.seen (r.pool.view g))) :
    Function.Injective (fullMap (r := r) (g := g)) := hsel

/-- A selection that is injective for every view: the first `2 * n` slots in order. -/
def positionalSeen (p : Uniform2752.Pool X) (n : ℕ) (h : 2 * n ≤ p.count) :
    p.View → Fin 2 × Fin n → Fin p.count :=
  fun _ s => Fin.castLE h (finProdFinEquiv s)

theorem positionalSeen_injective (p : Uniform2752.Pool X) (n : ℕ) (h : 2 * n ≤ p.count)
    (v : p.View) : Function.Injective (positionalSeen p n h v) :=
  fun _ _ e => finProdFinEquiv.injective ((Fin.castLE_injective h) e)

/-- What an address of a leaf join denotes: its node reduces to the pool low bits. -/
theorem denotes_leaf [Fintype X] [DecidableEq X] (r : Uniform2752.LowClash.FullReads X) (t : Fin 4)
    (hw : r.pool.width = Alias29.U2752.LeafAnswer.width t) (g : X → BitVec 256)
    (a : Fin r.pool.count) :
    (Alias29.U2752.LeafAnswer.node t (g (r.pool.addr a))).toNat % 2 ^ r.pool.width =
      (r.pool.low g a).val :=
  Uniform2752.LowClash.FullReads.packed_leaf (r := r) t hw g a

/-- What an address of a parent join denotes. -/
theorem denotes_parent [Fintype X] [DecidableEq X] (r : Uniform2752.LowClash.FullReads X) (hw : r.pool.width ≤ 120)
    (g : X → BitVec 256) (a : Fin r.pool.count) :
    (Alias29.U2752.PathMerge.parent (g (r.pool.addr a))).toNat % 2 ^ r.pool.width =
      (r.pool.low g a).val :=
  Uniform2752.LowClash.FullReads.packed_parent (r := r) hw g a

end Full

section Plan
variable {X : Type} [Fintype X] [DecidableEq X] {i : Fin 3}
  {x : (j : Uniform2752.Trees.sites i) → Uniform2752.JoinTails.Reads X i j.val.1}

/-- In a `FullJoinBuild` of tree `i`, every full join has child width `≤ 9`, so its address map
has `2 * n ≤ 18` entries. -/
theorem full_width_le (b : Uniform2752.LowClash.FullJoinBuild X i x)
    (k : Fin (Uniform2752.LowClash.FullFacts.fulls (Uniform2752.Trees.ht i)).length) :
    (b.rf k).n ≤ 9 := by
  rw [b.n_eq k]
  exact Uniform2752.LowClash.FullFacts.fulls_n_le i _
    (List.getElem_mem k.2)

end Plan

section Plan2
/-- RESTATEMENT of `plan_leaf_flags` (no consumer on main). The full joins of `plan lw hlw i` have child width `≤ 9` (so `2 * n ≤ 18` slots each). -/
theorem plan_full_slots_le (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) (i : Fin 3) :
    ∀ y ∈ Uniform2752.LevelsPlan.fullsP (Uniform2752.LevelsPlan.plan lw hlw i).shape,
      2 * y.2.1 ≤ 18 := by
  intro y hy
  have h := (Uniform2752.LevelsPlan.plan_leaf_flags lw hlw i).2 y hy
  omega

end Plan2

section NodeBridge
variable {Ω : Type} {l : ℕ} {price : ℝ}

/-- The node's key map `Node.address` is injective (`Node.ready`) at the view `o`, given the
coupling of the keys with the slots AT THIS `o`. `slot'` and `enc` are indexed by the view
`(j.split o).1`, as `Reads.select` and `FullReads.seen` are. -/
theorem ready_of_slot_at (j : Uniform2752.Reuse.Node Ω l price) {c : ℕ}
    (slot' : j.P → Fin j.n ⊕ Fin j.n → Fin c)
    (hs : ∀ p, Function.Injective (slot' p))
    (enc : j.P → j.γ → Fin c) (o : Ω)
    (hc : ∀ i, enc (j.split o).1 (j.address (j.split o).1 i) = slot' (j.split o).1 i) :
    Uniform2752.Reuse.Node.ready j o := by
  intro u v e
  apply hs (j.split o).1
  rw [← hc u, ← hc v, e]

/-- The node's key map `Node.address` is injective (`Node.ready`) when the slot map is injective
for every view and `enc` couples the keys to the slots. REPAIRED: `slot'` and `enc` take the
view `p : j.P` (the earlier version did not, which made `hcouple` unsatisfiable). Hypotheses `hs`,
`hcouple` are NOT derivable from main (see the module docstring). -/
theorem ready_of_slot (j : Uniform2752.Reuse.Node Ω l price) {c : ℕ}
    (slot' : j.P → Fin j.n ⊕ Fin j.n → Fin c)
    (hs : ∀ p, Function.Injective (slot' p))
    (enc : j.P → j.γ → Fin c)
    (hcouple : ∀ o i, enc (j.split o).1 (j.address (j.split o).1 i) = slot' (j.split o).1 i)
    (o : Ω) :
    Uniform2752.Reuse.Node.ready j o :=
  ready_of_slot_at j slot' hs enc o (hcouple o)

/-- With the slots coupled, the node values are injective as soon as there is no clash
(`Node.unique`; its `covers` and `small` are fields of the node, see section `Exam`). -/
theorem value_injective_of_slot [Fintype Ω] (j : Uniform2752.Reuse.Node Ω l price) {c : ℕ}
    (slot' : j.P → Fin j.n ⊕ Fin j.n → Fin c)
    (hs : ∀ p, Function.Injective (slot' p))
    (enc : j.P → j.γ → Fin c)
    (hcouple : ∀ o i, enc (j.split o).1 (j.address (j.split o).1 i) = slot' (j.split o).1 i)
    (o : Ω) (hc : ¬ j.clash o) :
    Function.Injective (j.value o) :=
  Uniform2752.Reuse.Node.unique j o (ready_of_slot j slot' hs enc hcouple o) hc

end NodeBridge

section Feed

/-- The conditional form the consumers use. For a family of nodes `node a`, `a : Fin k`, and a
hypothesis `Pre o a` (the predecessors are `Full`), if the slots are coupled whenever `Pre o a`
holds, then `(node a).ready o` follows from `Pre o a`. This is the shape of `Bottom.feed`
(`Pre o a := ∀ b, b < a → (node b).Full o`, see `bottom_feed_of_slot`) and of `Network.feed`
(`Pre o a := (∀ b, (bottom.node b).Full o) ∧ ∀ b, b < a → (node b).Full o`; curry the two
hypotheses). The coupling `hcouple` is still a hypothesis. -/
theorem feed_of_slot {Ω : Type} {k : ℕ} {w : Fin k → ℕ} {pr : Fin k → ℝ}
    (node : ∀ a, Uniform2752.Reuse.Node Ω (w a) (pr a)) {c : Fin k → ℕ}
    (slot' : ∀ a, (node a).P → Fin (node a).n ⊕ Fin (node a).n → Fin (c a))
    (hs : ∀ a p, Function.Injective (slot' a p))
    (enc : ∀ a, (node a).P → (node a).γ → Fin (c a))
    (Pre : Ω → Fin k → Prop)
    (hcouple : ∀ o a, Pre o a → ∀ i,
      enc a ((node a).split o).1 ((node a).address ((node a).split o).1 i) =
        slot' a ((node a).split o).1 i) :
    ∀ o a, Pre o a → Uniform2752.Reuse.Node.ready (node a) o :=
  fun o a h => ready_of_slot_at (node a) (slot' a) (hs a) (enc a) o (hcouple o a h)

/-- `Bottom.feed` for the nodes of a bottom: `ready` given that the earlier nodes are `Full`. -/
theorem bottom_feed_of_slot {Ω : Type} [Fintype Ω] {k : ℕ} {w : Fin k → ℕ}
    (node : ∀ a, Uniform2752.Reuse.Node Ω (w a) 0) {c : Fin k → ℕ}
    (slot' : ∀ a, (node a).P → Fin (node a).n ⊕ Fin (node a).n → Fin (c a))
    (hs : ∀ a p, Function.Injective (slot' a p))
    (enc : ∀ a, (node a).P → (node a).γ → Fin (c a))
    (hcouple : ∀ o a, (∀ b, b < a → Uniform2752.Reuse.Node.Full (node b) o) → ∀ i,
      enc a ((node a).split o).1 ((node a).address ((node a).split o).1 i) =
        slot' a ((node a).split o).1 i) :
    ∀ o a, (∀ b, b < a → Uniform2752.Reuse.Node.Full (node b) o) →
      Uniform2752.Reuse.Node.ready (node a) o :=
  feed_of_slot node slot' hs enc
    (fun o a => ∀ b, b < a → Uniform2752.Reuse.Node.Full (node b) o) hcouple

end Feed

section Exam

/-- `Node.unique` also uses `Node.covers` and `Node.small` (`exam ≤ 46340`). For a node built
from a pool with `2 * widths i d.succ ≤ 21976`, take `exam := n + n` (`seenOf`): -/
theorem exam_small {n : ℕ} (h : 2 * n ≤ 21976) : n + n ≤ 46340 := by omega

/-- The same, stated for the child width of a charged join. -/
theorem exam_small_widths (i : Fin 3) (d : Fin 8)
    (h : 2 * (Uniform2752.JoinTails.widths i).get d.succ ≤ 21976) :
    (Uniform2752.JoinTails.widths i).get d.succ + (Uniform2752.JoinTails.widths i).get d.succ
      ≤ 46340 :=
  exam_small h

/-- The examined keys of a node built from a pool: the `n + n` keys of `address p`, in order. -/
def seenOf {P γ : Type} {n : ℕ} (address : P → Fin n ⊕ Fin n → γ) (p : P) (k : Fin (n + n)) : γ :=
  address p (finSumFinEquiv.symm k)

/-- `Node.covers` for `seen := seenOf address`. -/
theorem seenOf_covers {P γ : Type} {n : ℕ} (address : P → Fin n ⊕ Fin n → γ) (p : P)
    (i : Fin n ⊕ Fin n) : ∃ k, seenOf address p k = address p i :=
  ⟨finSumFinEquiv i, by simp only [seenOf, Equiv.symm_apply_apply]⟩

end Exam

section Reslice

/-- `limb N l x` mod `2^l` is the `Fin (2^l)` component. -/
theorem finProd_mod {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b)).val % n = b.val := by
  change (b.val + n * a.val) % n = b.val
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt b.isLt

theorem limb_mod (N l : ℕ) (x : Fin N × Fin (2 ^ l)) :
    (Uniform2752.Clash.limb N l x).val % 2 ^ l = x.2.val := by
  unfold Uniform2752.Clash.limb
  exact finProd_mod _ _

/-- `Node.split` lands in `γ → Limb l` (`Fin (2^64) × Fin (2^l)`), `Pool.split` in
`Fin count → Fin (2^width)`. With `l = pool.width` (from main: `Pool.wide : 119 ≤ width`, parents
`width ≤ 120`, nodes `l = 119 ∨ l = 120`; see `pool_width_cases`), the low component of a limb
is a pool low value. -/
def lowOfLimb {l w : ℕ} (h : l = w) (x : Uniform2752.Clash.Limb l) : Fin (2 ^ w) :=
  Fin.cast (by rw [h]) x.2

theorem lowOfLimb_val {l w : ℕ} (h : l = w) (x : Uniform2752.Clash.Limb l) :
    (lowOfLimb h x).val = x.2.val := rfl

/-- The re-slicing equivalence `Limb l ≃ Fin (2^64) × Fin (2^w)` for `l = w`. -/
def resliceEquiv {l w : ℕ} (h : l = w) :
    Uniform2752.Clash.Limb l ≃ Fin (2 ^ 64) × Fin (2 ^ w) :=
  Equiv.prodCongr (Equiv.refl _) (finCongr (by rw [h]))

theorem resliceEquiv_snd {l w : ℕ} (h : l = w) (x : Uniform2752.Clash.Limb l) :
    (resliceEquiv h x).2 = lowOfLimb h x :=
  Fin.ext rfl

/-- The limb value reduces to the pool low value: if the low component of `x` is the pool low at
`a`, then `limb x` is congruent to it modulo `2^pool.width` (as `FullReads.packed_leaf` /
`packed_parent` give for the node values). -/
theorem limb_mod_pool {l w : ℕ} (h : l = w) (x : Uniform2752.Clash.Limb l) (v : Fin (2 ^ w))
    (hx : lowOfLimb h x = v) :
    (Uniform2752.Clash.limb (2 ^ 64) l x).val % 2 ^ w = v.val := by
  rw [← hx, lowOfLimb_val]
  subst h
  exact limb_mod _ _ x

theorem node_mod_pool {X : Type} (p : Uniform2752.Pool X) {l : ℕ} (h : l = p.width)
    (x : Uniform2752.Clash.Limb l) (g : X → BitVec 256) (a : Fin p.count)
    (hx : lowOfLimb h x = p.low g a) :
    (Uniform2752.Clash.limb (2 ^ 64) l x).val % 2 ^ p.width = (p.low g a).val :=
  limb_mod_pool h x _ hx

/-- A pool of a parent join has width 119 or 120, matching `Node` widths `l = 119 ∨ l = 120`. -/
theorem pool_width_cases {X : Type} (p : Uniform2752.Pool X) (h : p.width ≤ 120) :
    p.width = 119 ∨ p.width = 120 := by
  have := p.wide
  omega

end Reslice

section Leaf
open Uniform2752.Reuse.Tree

/-- Leaf join: `Source.address` of two tips is the identity on `Fin n ⊕ Fin n`. -/
theorem tip_address_inl (n : ℕ) (pos : 0 < n)
    (p : Source.Below (Source.tip n pos) (Source.tip n pos)) (s : Fin n) :
    Source.address (Source.tip n pos) (Source.tip n pos) p (Sum.inl s) = Sum.inl s := by
  have h : s.val < (List.finRange n).length := by simpa using s.isLt
  simp only [Source.address, Source.tip, Sum.elim_inl]
  congr 1
  rw [List.getD_eq_getElem _ _ h]
  apply Fin.ext
  simp

theorem tip_address_inr (n : ℕ) (pos : 0 < n)
    (p : Source.Below (Source.tip n pos) (Source.tip n pos)) (s : Fin n) :
    Source.address (Source.tip n pos) (Source.tip n pos) p (Sum.inr s) = Sum.inr s := by
  have h : s.val < (List.finRange n).length := by simpa using s.isLt
  simp only [Source.address, Source.tip, Sum.elim_inr]
  congr 1
  rw [List.getD_eq_getElem _ _ h]
  apply Fin.ext
  simp

/-- Leaf join: `Source.address` is injective, no hypothesis. -/
theorem tip_address_injective (n : ℕ) (pos : 0 < n)
    (p : Source.Below (Source.tip n pos) (Source.tip n pos)) :
    Function.Injective (Source.address (Source.tip n pos) (Source.tip n pos) p) := by
  rintro (s | s) (t | t) h
  · rw [tip_address_inl, tip_address_inl] at h
    exact h
  · rw [tip_address_inl, tip_address_inr] at h
    exact absurd h Sum.inl_ne_inr
  · rw [tip_address_inr, tip_address_inl] at h
    exact absurd h Sum.inr_ne_inl
  · rw [tip_address_inr, tip_address_inr] at h
    exact h

end Leaf

#print axioms slot_injective
#print axioms two_width_le
#print axioms chargedMap_injective
#print axioms chargedQuery_injective
#print axioms fullMap_injective
#print axioms positionalSeen_injective
#print axioms denotes_leaf
#print axioms denotes_parent
#print axioms full_width_le
#print axioms plan_full_slots_le
#print axioms ready_of_slot_at
#print axioms ready_of_slot
#print axioms value_injective_of_slot
#print axioms feed_of_slot
#print axioms bottom_feed_of_slot
#print axioms exam_small_widths
#print axioms seenOf_covers
#print axioms limb_mod
#print axioms limb_mod_pool
#print axioms node_mod_pool
#print axioms pool_width_cases
#print axioms tip_address_injective

end
end Uniform2752.AddressMap
