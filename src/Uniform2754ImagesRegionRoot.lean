import Uniform2754ImagesRegionTree
import Uniform2754ImagesStreamBill
namespace Uniform2754.Calls.Wire.Opening
noncomputable section
open scoped Classical
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
set_option exponentiation.threshold 600
variable (w : Width) (p : Place) (x : Bases) (r : Request) (a : Table)

theorem sameSearch :
    physicalOutcome w p x r (relevant w p a) = physicalOutcome w p x r a ∧
    used w p x r (relevant w p a) = used w p x r a := by
  have eq (i : Packet) (h : searchAt w p (physical i)) : relevant w p a i = a i := by
    change (if searchAt w p (physical i) then a i else 0) = _
    rw [if_pos h]
  have cap : (1+1)*2^(levels w).length ≤ 64 := by
    rw [Nat.mul_comm,(sizes w).2]
    exact width_le w
  obtain ⟨l,c⟩ := sameBranch (relevant w p a) a w p x (levels w) 0 (sizes w).1
    ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans cap) (fun i h => eq i (.inl (.inl h)))
  obtain ⟨u,d⟩ := sameBranch (relevant w p a) a w p x (levels w) 1 (sizes w).1
    cap (fun i h => eq i (.inl (.inr h)))
  have s := sameChannel (relevant w p a) a p .offer (fun i h => eq i (.inr h))
  have out : physicalOutcome w p x r (relevant w p a) = physicalOutcome w p x r a := by
    simp only [physicalOutcome,directOffers,l,u,s]
  exact ⟨out,by simp only [used,rootDemand,out,l,u,c,d]⟩

theorem originalReplay (x : Table → Bases) (r : Table → Request) :
    RootReplay w p (x a) (r a) a (chargeAt w p x r a).work
      ((physicalOutcome w p (x a) (r a) a).1,failAt w p x r a) := by
  obtain ⟨e,f⟩ := sameSearch w p (x a) (r a) a
  rw [chargeAt,meterExact,f,failAt,e]
  exact replayRoot w p (x a) (r a) a
#print axioms originalReplay
end
end Uniform2754.Calls.Wire.Opening
