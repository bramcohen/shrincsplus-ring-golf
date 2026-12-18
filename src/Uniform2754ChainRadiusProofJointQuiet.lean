import Uniform2754ChainRadiusProofJointResidual
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint

theorem isHot (a b : ℕ) : ((a:ℚ)/2048,b) = keyHot ↔ a=8 ∧ b=1 := by
  simp only [keyHot,Prod.mk.injEq,div_left_inj' (by norm_num : (2048:ℚ) ≠ 0)]
  norm_cast

theorem hotIdentity {freq : Code → ℕ} {cs : List Code} {x : Summary8}
    (h : Reached freq cs x) (sub : ∀ c ∈ cs,c ∈ ten) :
    x.1 .young + x.2 (.kind keyHot) = x.1 .age := by
  induction h with
  | zero => rfl
  | @add cs c x i hi tail ih =>
    have b := ih (fun j hj => sub j (by simp [hj]))
    have all : ∀ c ∈ ten,feature c .young + feature c (.kind keyHot) =
        feature c .age := by
      intro t ht
      simp only [ten,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [feature,isHot] <;> decide
    have a := congrArg (i * ·) (all c (sub c (by simp)))
    rw [Nat.mul_add] at a
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    omega

theorem fullEq (freq : Code → ℕ) :
    fullHot (ten.map (groupOf 1 0 28 freq)) = stock freq ten (.kind keyHot) := by
  simp only [stock,fullHot,ten,feature,groupOf,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Pi.zero_apply]
  
def quietCell (freq : Code → ℕ) (m t D J : ℕ) :=
  binSum (catalogue freq) (fun x => if x.1 .young=x.1 .age then
    Assignment.aggregate (residual freq x)
      (pointTest m t D J (position 1 0 28 x.1)) else 0)

theorem quietJoint (freq : Code → ℕ) (m t D J : ℕ) :
    quietCell freq m t D J =
      jointSweep ((ten.map (groupOf 1 0 28 freq)).map keep)
        (pairTest m t D J) := by
  rw [suppressed,fullEq,quietCell]
  refine mapCodes 1 0 28 freq ten (fun _ t => t) _ _ ?_
  intro x L ok
  have eq : poolCounts L keyHot = stock freq ten (.kind keyHot) ↔ x.1 .young=x.1 .age := by
    have a := hotIdentity ok.1 (fun _ t => t)
    have b := ok.2.1 keyHot
    omega
  simp only [eq,restoreResidual ok,pointRestore _ _ _ _ _ L ok.2.2]

#print axioms quietJoint
end Joint

namespace Joint

def quietGroups (freq : Code → ℕ) : List Group :=
  [⟨freq (2,1,2,1),2,2,1,29⟩,⟨freq (4,1,4,1),4,4,1,29⟩,⟨freq (8,0,8,1),0,8,1,29⟩]

theorem quietCoefficient (freq : Code → ℕ) (m t D J : ℕ)
    (cn : span (coldGroups freq) ≤ 28) (hn : span (hotGroups freq) ≤ 28)
    (hm : m ≤ 28) (ht : t ≤ 28)
    (safeC : jointPack 29 1 ((coldGroups freq).map (setLane 1)) < 2^128)
    (safeH : jointPack 28 1 ((quietGroups freq).map (setLane 1)) < 2^128) :
    quietCell freq m t D J =
      lanePrice (coldGroups freq) 0 m D * lanePrice (quietGroups freq) 1 t J := by
  have eq : (ten.map (groupOf 1 0 28 freq)).map keep =
      (coldGroups freq).map (setLane 1) ++ (quietGroups freq).map (setLane 29) := by
    simp only [coldGroups,coldCodes,groupOf,quietGroups,ten,setLane,keep,position,feature,
      List.map_cons,List.map_nil,isHot] <;> norm_num
  rw [quietJoint,eq]
  apply pairRead (coldGroups freq) (quietGroups freq) _ _ _ _ cn hn hm ht _ _ safeC safeH
  · intro c hc
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    exact (show ∀ k ∈ coldCodes,k.2.2.2=0 by decide) k hk
  simp [quietGroups]

#print axioms quietCoefficient
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
