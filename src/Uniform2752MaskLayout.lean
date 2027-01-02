import Uniform2752FailureMask
import Uniform2752PacketClassifier
/-!
# A concrete Layout from a query classification (FailureScope §§2.2, 3)

FailureScope §2.2: `F(i) = G ∪ (all blocks strictly higher) ∪ J(i)`. Here a row address is
`Addr` (top `Fin 412`, suffix `Tail`, branch `Branch`, leaf `P`) and the blocks are the fibres of
one function `row : Query → Option Addr`, so distinct blocks are disjoint by construction.

* `Classes`: `row` and the common set `G` (coefficient, chain and HT3 cells), with `hG` (no cell
  of `G` lies in a block).
* `Classes.layout`: the `Layout D` with `J(a) = {q ∈ D | row q = some a}`, inclusion as block, and
  `F(a) = G ∪ {q | row q is strictly higher} ∪ J(a)`. Every Layout field is proved: `own`,
  `apart`, the three owner exclusions, the three lower-block exclusions `low_*`, `fixed_*`
  (fixed := G, `fixed_G`) and `up_*`.
* `htAddr`: the HT tips and joins of FailureScope §2's table, read with `classifyQuery`
  (PacketClassifier, on main): `htLeafFirst/htLeafAgain/htMerkle layer tree …` at layer 2, 1, 0
  give top `d = tree`, suffix `tree = c + 512 d`, branch `tree = b + 1024 (c + 512 d)` (`b < 992`).
* `rowOf extra`: `htAddr` first, else `extra` (the judge draws and owner blocks).

NAMED INPUTS: `extra : Query → Option Addr` (judge ℓ draws of tree i, owner blocks Bₚ) and `G` with
`hG`. MISSING ON MAIN for a concrete `extra`: (1) a judge-draw constructor or classifier class
keeping the leaf and parent-tree fields (`classifyWords` gives only `.offer layer`); (2) the owner
place `p` of kind 5/6 packets and of the layer-0 offer (`classifyWords` drops word one there); a
2,752 form of `Wire.upper` and of the ring inputs Lₚ of Bₚ; (3) the class list of `G`.
-/
namespace Uniform2752.Reuse.Mask
open ShrincsGolf Finset
open Short2755.Primary.RootGame.FitsCert
open Alias29.U2752.PacketClassifier (classifyQuery PacketKind)
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- A row address. -/
inductive Addr where
  | top (t : Fin 412)
  | suffix (s : Tail)
  | branch (b : Branch)
  | leaf (p : P)
  deriving DecidableEq

/-- Row height: top 3, suffix 2, branch 1, leaf 0. -/
def Addr.rank : Addr → ℕ
  | .top _ => 3
  | .suffix _ => 2
  | .branch _ => 1
  | .leaf _ => 0

/-- NAMED INPUT. The block classification and the common fixed set. -/
structure Classes where
  row : Query → Option Addr
  G : Set Query
  hG : ∀ q ∈ G, row q = none

namespace Classes
variable (C : Classes) {D : Finset Query}

/-- `F(a) = G ∪ strictly higher blocks ∪ J(a)`, on D. -/
def F (a : Addr) : Set D :=
  {q | q.1 ∈ C.G ∨ (∃ b, C.row q.1 = some b ∧ a.rank < b.rank) ∨ C.row q.1 = some a}

def rowLayout {A : Type} (f : A → Addr) (hf : Function.Injective f)
    (hr : ∀ a b, (f a).rank = (f b).rank) : RowLayout D A where
  J a := {q : D // C.row q.1 = some (f a)}
  block a := Function.Embedding.subtype _
  F a := C.F (f a)
  own a j := Or.inr (Or.inr j.2)
  apart a b hne j := by
    have hj : C.row ((Function.Embedding.subtype _ j : D) : Query) = some (f a) := j.2
    rintro (hG | ⟨c, hc, hlt⟩ | hb)
    · exact absurd (C.hG _ hG) (by rw [hj]; simp)
    · rw [hj] at hc; cases hc; rw [hr b a] at hlt; exact lt_irrefl _ hlt
    · rw [hj] at hb; exact hne (hf (Option.some.inj hb).symm)

theorem mem_F_of_higher {a b : Addr} (h : a.rank < b.rank) (q : D) (hq : C.row q.1 = some b) :
    q ∈ C.F a := Or.inr (Or.inl ⟨b, hq, h⟩)

theorem not_mem_F_lower {a b : Addr} (h : b.rank < a.rank) (q : D) (hq : C.row q.1 = some b) :
    q ∉ C.F a := by
  rintro (hG | ⟨c, hc, hlt⟩ | ha)
  · exact absurd (C.hG _ hG) (by rw [hq]; simp)
  · rw [hq] at hc; cases hc; omega
  · rw [hq] at ha; cases ha; exact lt_irrefl _ h

/-- The Layout of FailureScope §2.2 for the classification `C`. -/
def layout (D : Finset Query) : Layout D where
  top := C.rowLayout Addr.top (fun _ _ h => by cases h; rfl) fun _ _ => rfl
  suffix := C.rowLayout Addr.suffix (fun _ _ h => by cases h; rfl) fun _ _ => rfl
  branch := C.rowLayout Addr.branch (fun _ _ h => by cases h; rfl) fun _ _ => rfl
  leaf := C.rowLayout Addr.leaf (fun _ _ h => by cases h; rfl) fun _ _ => rfl
  owner_top p j t := C.not_mem_F_lower (by simp [Addr.rank]) _ j.2
  owner_suffix p j s := C.not_mem_F_lower (by simp [Addr.rank]) _ j.2
  owner_branch p j b := C.not_mem_F_lower (by simp [Addr.rank]) _ j.2
  low_top_suffix s j t := C.not_mem_F_lower (by simp [Addr.rank]) _ j.2
  low_top_branch b j t := C.not_mem_F_lower (by simp [Addr.rank]) _ j.2
  low_suffix_branch b j s := C.not_mem_F_lower (by simp [Addr.rank]) _ j.2
  fixed := {q | q.1 ∈ C.G}
  fixed_top _ _ h := Or.inl h
  fixed_suffix _ _ h := Or.inl h
  fixed_branch _ _ h := Or.inl h
  fixed_leaf _ _ h := Or.inl h
  up_suffix s t j := C.mem_F_of_higher (by simp [Addr.rank]) _ j.2
  up_branch_top b t j := C.mem_F_of_higher (by simp [Addr.rank]) _ j.2
  up_branch b s j := C.mem_F_of_higher (by simp [Addr.rank]) _ j.2
  up_leaf_top p t j := C.mem_F_of_higher (by simp [Addr.rank]) _ j.2
  up_leaf_suffix p s j := C.mem_F_of_higher (by simp [Addr.rank]) _ j.2
  up_leaf p b j := C.mem_F_of_higher (by simp [Addr.rank]) _ j.2

/-- Every cell of G is held fixed (G is `Classes` data, not a field of the abstract Layout). -/
theorem fixed_G (D : Finset Query) : ∀ q : D, q.1 ∈ C.G → q ∈ (C.layout D).fixed :=
  fun _ h => h

end Classes

/-- The address of an HT tree number at HT layer `l` (FailureScope §2's table). -/
def treeAddr (l n : ℕ) : Option Addr :=
  if l = 2 then
    if h : n < 412 then some (.top ⟨n, h⟩) else none
  else if l = 1 then
    if h : n < 512 * 412 then
      some (.suffix (⟨n % 512, Nat.mod_lt _ (by decide)⟩, ⟨n / 512, by omega⟩))
    else none
  else if l = 0 then
    if h : n % 1024 < 992 ∧ n / 1024 < 512 * 412 then
      some (.branch (⟨n % 1024, h.1⟩, ⟨n / 1024 % 512, Nat.mod_lt _ (by decide)⟩,
        ⟨n / 1024 / 512, by omega⟩))
    else none
  else none

/-- HT tips and joins (kinds 1, 9, 2 at layers 0–2), by `classifyQuery`. -/
def htAddr (q : Query) : Option Addr :=
  match classifyQuery q with
  | .htLeafFirst l n _ => treeAddr l n
  | .htLeafAgain l n _ => treeAddr l n
  | .htMerkle l n _ _ _ => treeAddr l n
  | _ => none

/-- The classification: HT tips and joins first, else `extra` (judge draws, owner blocks). -/
def rowOf (extra : Query → Option Addr) (q : Query) : Option Addr :=
  match htAddr q with
  | some a => some a
  | none => extra q

theorem treeAddr_top (d : Fin 412) : treeAddr 2 d.val = some (.top d) := by
  simp [treeAddr, d.isLt]

theorem treeAddr_suffix (s : Tail) : treeAddr 1 (s.1.val + 512 * s.2.val) = some (.suffix s) := by
  obtain ⟨c, d⟩ := s
  have hc := c.isLt; have hd := d.isLt
  have h : c.val + 512 * d.val < 512 * 412 := by omega
  simp only [treeAddr, show (1:ℕ) ≠ 2 by decide, if_false, if_true, dif_pos h]
  refine congrArg (fun x => some (Addr.suffix x)) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp <;> omega

end
end Uniform2752.Reuse.Mask
