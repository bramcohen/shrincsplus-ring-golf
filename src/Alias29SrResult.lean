import Alias29SrProfile
import Alias29SrLeaves
import Alias29TreeBoth

namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp FieldTree FieldTree.Sr
set_option maxRecDepth 4200
set_option maxHeartbeats 160000
noncomputable section

structure Picked where
  leaves : List Value
  pair : VT × VT

def searchTop (xs : List Value) :=
  Option.map (Picked.mk xs) <$> searchP (htCtx 3 0 (xs.map toNode)) (htShape 3) 9

def root (sk : SecretKey) := (topOps sk fullNode).compute searchTop
def topWord (x : VT) : BitVec 128 := x.val.extractLsb' 0 128
def plan (sk : SecretKey) (step : Picked → BitVec 256 → Loop.Body) : Startup.Plan Picked where
  root := root sk
  left p := topWord p.pair.1
  right p := topWord p.pair.2
  step := step
structure Picked.At (p : Picked) (s : MachineState) : Prop where
  len : p.leaves.length = 412
  legal : AllLegal p.leaves
  nodes : Leaves s p.leaves
  found : PairAt s 327680 (htShape 3) p.pair

variable {u v : MachineState} {a : Word} {x : Node}
theorem nodeEq (e : ∀ a, v.getMem a = u.getMem a) (h : NodeAt u a x) : NodeAt v a x :=
  ⟨(e _).trans h.1,(e _).trans h.2.1,(e _).trans h.2.2⟩

theorem vtEq (e : ∀ a, v.getMem a = u.getMem a) :
    ∀ (x : VT) i, VTAt u a x i → VTAt v a x i
  | .low _ _, _, h => ⟨nodeEq e h.1,(e _).trans h.2⟩
  | .up _ _ _, _, h => ⟨nodeEq e h.1,vtEq e _ _ h.2.1,vtEq e _ _ h.2.2⟩

theorem Picked.At.same {p : Picked} (h : Picked.At p u) (e : ∀ a, v.getMem a = u.getMem a) :
    Picked.At p v :=
  ⟨h.len,h.legal,fun i hi => ⟨(e _).trans (h.nodes i hi).1,(e _).trans (h.nodes i hi).2.1,
    (e _).trans (h.nodes i hi).2.2⟩,h.found.fit,vtEq e _ _ h.found.left,vtEq e _ _ h.found.right⟩

theorem pickedWord {t : Tr} {w : VT} (h : Fit t w) (g : NodeAt u a w.val) : Pk.NodeAt u a (topWord w) := by
  have ok : InMerkle w.val := by cases t <;> cases w <;> simp only [Fit,VT.val] at * <;> tauto
  have e := merkle_hiBit_zero ok
  rw [NodeAt,e] at g
  unfold Pk.NodeAt topWord Startup.nodeLo0 Startup.nodeLo1
  rw [BitVec.extractLsb'_extractLsb'_of_le (by decide),BitVec.extractLsb'_extractLsb'_of_le (by decide)]
  exact g

theorem pickedReg {t : Tr} {w : VT} {i : Nat} (h : Fit t w) (g : VTAt u a w i) :
    Pk.NodeAt u (a + BitVec.ofNat 64 (32*i)) (topWord w) :=
  pickedWord h (by cases w <;> exact g.1)

theorem bothPicked {p : VT × VT} (h : PairAt u 327680 (htShape 3) p) :
    Pk.NodeAt u 0x50040 (topWord p.1) ∧ Pk.NodeAt u 0x50060 (topWord p.2) := by
  have pair : ∃ l r, Fit l p.1 ∧ Fit r p.2 := by
    have a := h.fit
    generalize htShape 3 = t at a
    cases t with
    | tip _ => contradiction
    | join _ _ l r => exact ⟨l,r,a⟩
  obtain ⟨_,_,l,r⟩ := pair
  exact ⟨pickedReg l h.left,pickedReg r h.right⟩
#print axioms bothPicked
end
end Alias29.Images.Tree
