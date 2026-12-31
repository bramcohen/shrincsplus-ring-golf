import Alias29SrTwins
import Alias29SrContext
import Alias29TreeKeyLeaf
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base FieldTree FieldTree.Sr
set_option maxRecDepth 4400
set_option maxHeartbeats 180000

def toNode (v : Value) : Node :=
  BitVec.ofNat 1 v.2.2.toNat ++ v.2.1 ++ v.1

theorem from_to {v : Value} (h : Legal v) : fromNode (toNode v) = v := by
  apply Prod.ext
  · exact BitVec.extractLsb'_append_eq_right
  apply Prod.ext
  · change (toNode v).extractLsb' 64 64 = v.2.1
    rw [toNode,BitVec.extractLsb'_append_eq_of_le (by decide)]
    exact BitVec.extractLsb'_append_eq_right
  · change BitVec.ofNat 64 (nodeHiBit (toNode v)) = v.2.2
    unfold Legal at h
    apply BitVec.eq_of_toNat_eq
    rcases show v.2.2.toNat = 0 ∨ v.2.2.toNat = 1 by omega with e|e <;>
      rw [nodeHiBit,toNode,BitVec.getLsbD_append,if_neg (show ¬128 < 64 by decide),BitVec.getLsbD_append,if_neg (show ¬128-64 < 64 by decide),e] <;> decide

theorem to_from (x : Node) : toNode (fromNode x) = x := by
  have hi : BitVec.ofNat 1 (BitVec.ofNat 64 (nodeHiBit x)).toNat = x.extractLsb' 128 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 := by omega
    subst i
    rw [BitVec.getLsbD_extractLsb',Nat.add_zero,nodeHiBit]
    cases e : x.getLsbD 128 <;> decide
  change BitVec.ofNat 1 (BitVec.ofNat 64 (nodeHiBit x)).toNat ++ x.extractLsb' 64 64 ++ x.extractLsb' 0 64 = x
  rw [hi,BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂:=128) rfl,
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂:=64) rfl]
  exact BitVec.extractLsb'_eq_self

variable {s : MachineState} {xs : List Value}

theorem leafStored (h : Leaves s xs) (g : AllLegal xs) {i : Nat} (hi : i < xs.length) :
    NodeAt s (BitVec.ofNat 64 (address i)) ((xs.map toNode).getD i 0) := by
  rw [getD_elem _ _ (by rw [List.length_map];exact hi),List.getElem_map]
  have v := h i hi
  rw [←from_to (g _ (List.getElem_mem hi))] at v
  exact v

theorem firstSlot {i : Nat} (hi : 206 ≤ i) (hj : i < 412) {p : Nat} (hp : p < 2) :
    let k := 9 - Nat.log2 i - 1
    let u := leafAtIdx 3 k (2*(i-2^i.log2)+p)
    u < 412 ∧ slot u = 2*i+p := by
  dsimp only
  by_cases b : i < 256
  · have e : i.log2 = 7 := (Nat.log2_eq_iff (by omega)).2 (by omega)
    rw [e,slot_eq]
    simp [leafAtIdx,htDeep]
    first | omega | split_ifs <;> omega
  · have e : i.log2 = 8 := (Nat.log2_eq_iff (by omega)).2 (by omega)
    rw [e,slot_eq]
    simp [leafAtIdx]
    first | omega | split_ifs <;> omega

theorem pairInputs (h : Leaves s xs) (g : AllLegal xs) (len : xs.length = 412)
    (i : Nat) (hi : tip0 3 ≤ i) (hj : i < 2 * tip0 3) :
    NodeAt s (327680#64 + BitVec.ofNat 64 (64*i)) (msLv (htCtx 3 0 (xs.map toNode)) 9 i).1 ∧
    NodeAt s (327680#64 + BitVec.ofNat 64 (64*i+32)) (msLv (htCtx 3 0 (xs.map toNode)) 9 i).2 := by
  have both (p : Nat) (hp : p < 2) :
      NodeAt s (327680#64 + BitVec.ofNat 64 (64*i+32*p))
       ((xs.map toNode).getD (leafAtIdx 3 (9-i.log2-1) (2*(i-2^i.log2)+p)) 0) := by
    obtain ⟨l,e⟩ := firstSlot hi hj hp
    have a := leafStored h g (l.trans_le len.ge)
    rw [address,e,show 327680+32*(2*i+p) = 327680+(64*i+32*p) by omega,BitVec.ofNat_add] at a
    exact a
  exact ⟨both 0 (by decide),both 1 (by decide)⟩
#print axioms pairInputs
end Alias29.Images.Tree
