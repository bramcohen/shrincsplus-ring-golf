import Uniform2754ImagesMark
namespace Alias29.U2754.Images.Bank
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node Ans merkleNodeOf rsd)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 35000

def legalPair (p : Node × Node) := p.1.toNat < 131*2^120 ∧ p.2.toNat < 131*2^120 ∧
    p.1.toNat % 2^19 = p.2.toNat % 2^19
def asPair {p : Node × Node} (h : legalPair p) : Pair :=
  ⟨⟨p.1.toNat,h.1⟩,⟨p.2.toNat,h.2.1⟩,h.2.2⟩

theorem node_bound (a : Ans) : (merkleNodeOf a).toNat < 131*2^120 := by
  rw [Alias29.Shortage.toNat_merkle]
  unfold Alias29.Shortage.HI_A
  omega

variable {l r : Shp} {n : ℕ} (o : Orc Node Ans (join 19 n l r)) (p : Node × Node)
theorem selected_legal (h : p ∈ sel merkleNodeOf rsd (join 19 n l r) o) : legalPair p := by
  rw [sel_join] at h
  obtain ⟨a,b,c⟩ := (mem_prs _ _ _ p).mp (List.mem_of_mem_take h)
  obtain ⟨i,_,e,_⟩ := (mem_luv _ _ _ _ _).mp a
  obtain ⟨j,_,f,_⟩ := (mem_luv _ _ _ _ _).mp b
  refine ⟨by rw [← e];exact node_bound _,by rw [← f];exact node_bound _,?_⟩
  exact congrArg Fin.val (of_decide_eq_true c : rsd 19 p.1 = rsd 19 p.2)

theorem lazy_legal (h : p ∈ lst merkleNodeOf rsd (join 19 n l r) o) : legalPair p := by
  rw [lst] at h
  obtain ⟨c,a,b⟩ := mem_disc _ _ _ _ p (List.mem_of_mem_take h)
  obtain ⟨i,_,e⟩ := List.mem_map.mp (List.mem_of_mem_take a)
  obtain ⟨j,_,f⟩ := List.mem_map.mp (List.mem_of_mem_take b)
  refine ⟨by rw [← e];exact node_bound _,by rw [← f];exact node_bound _,?_⟩
  exact congrArg Fin.val (of_decide_eq_true c : rsd 19 p.1 = rsd 19 p.2)
#print axioms selected_legal
#print axioms lazy_legal
end Alias29.U2754.Images.Bank
