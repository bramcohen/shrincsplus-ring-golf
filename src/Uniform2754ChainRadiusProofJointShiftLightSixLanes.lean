import Uniform2754ChainRadiusProofJointShiftLightLaneStrong
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk


open Polynomial _root_.Uniform2754.Small.Packed

namespace SmallLane

def factor (e u : ℕ) : ℕ[X] :=
  Polynomial.C e * Polynomial.X^1 + (Polynomial.C u * Polynomial.X^29 + 1)

theorem factorLe {e u a : ℕ} (he : e ≤ a) (hu : u ≤ a) :
    extraPoly (factor e u) (factor a a) := by
  unfold factor
  refine ⟨Polynomial.C (a-e) * Polynomial.X^1 + Polynomial.C (a-u)*Polynomial.X^29, ?_⟩
  have E : Polynomial.C a = Polynomial.C e + (Polynomial.C (a-e) : ℕ[X]) := by
    rw [← map_add,Nat.add_sub_of_le he]
  have U : Polynomial.C a = Polynomial.C u + (Polynomial.C (a-u) : ℕ[X]) := by
    rw [← map_add,Nat.add_sub_of_le hu]
  conv_lhs => lhs; lhs; rw [E]
  conv_lhs => rhs; lhs; lhs; rw [U]
  rw [add_mul,add_mul]
  ac_rfl

def coldList (n a b : ℕ) : List LatePair.Joint.Group :=
  [⟨n-a-b,2,2,0,1⟩,⟨a,4,4,0,1⟩,⟨b,8,8,0,1⟩]

theorem relax (g : Code → ℕ) :
    extraPoly (jointSeries 29 ((coldGroups g).map (setLane 1)))
      (jointSeries 29 ((coldList (span (coldGroups g))
        (g (1,0,4,0)+g (4,0,4,0)) (g (1,0,8,0)+g (8,0,8,0))).map (setLane 1))) := by
  have e : span (coldGroups g) - (g (1,0,4,0)+g (4,0,4,0)) - (g (1,0,8,0)+g (8,0,8,0)) =
      g (1,0,1,0)+g (1,0,2,0)+g (2,0,2,0) := by
    simp only [span,coldGroups,coldCodes,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,groupOf]
    omega
  change extraPoly
    (factor 1 1 ^ g (1,0,1,0) * (factor 1 2 ^ g (1,0,2,0) *
    (factor 1 4 ^ g (1,0,4,0) * (factor 1 8 ^ g (1,0,8,0) *
    (factor 2 2 ^ g (2,0,2,0) * (factor 4 4 ^ g (4,0,4,0) *
    (factor 8 8 ^ g (8,0,8,0) * 1)))))))
    (factor 2 2 ^ (span (coldGroups g) - (g (1,0,4,0)+g (4,0,4,0)) - (g (1,0,8,0)+g (8,0,8,0))) *
    (factor 4 4 ^ (g (1,0,4,0)+g (4,0,4,0)) * (factor 8 8 ^ (g (1,0,8,0)+g (8,0,8,0)) * 1)))
  have order : factor 2 2 ^ (g (1,0,1,0)+g (1,0,2,0)+g (2,0,2,0)) *
      (factor 4 4 ^ (g (1,0,4,0)+g (4,0,4,0)) * (factor 8 8 ^ (g (1,0,8,0)+g (8,0,8,0)) * 1)) =
      factor 2 2 ^ g (1,0,1,0) * (factor 2 2 ^ g (1,0,2,0) *
      (factor 4 4 ^ g (1,0,4,0) * (factor 8 8 ^ g (1,0,8,0) *
      (factor 2 2 ^ g (2,0,2,0) * (factor 4 4 ^ g (4,0,4,0) *
      (factor 8 8 ^ g (8,0,8,0) * 1)))))) := by
    simp only [pow_add]
    ac_rfl
  rw [e,order]
  iterate 4 refine extraPolyMul (extraPolyPow (factorLe (by decide) (by decide)) _) ?_
  exact ⟨0,by rw [add_zero]⟩

theorem relaxWord (g : Code → ℕ) (x y : ℕ) (h : span (coldGroups g) ≤ 28) :
    laneWord (coldGroups g) 0 x y ≤
    laneWord (coldList (span (coldGroups g))
        (g (1,0,4,0)+g (4,0,4,0)) (g (1,0,8,0)+g (8,0,8,0))) 0 x y := by
  let M := coldList (span (coldGroups g))
        (g (1,0,4,0)+g (4,0,4,0)) (g (1,0,8,0)+g (8,0,8,0))
  have fit : (jointSeries 29 ((coldGroups g).map (setLane 1))).eval 1 < 2^128 := by
    rw [jointEval]
    refine safeLane _ _ h ?_
    intro c hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    exact (show ∀ z ∈ coldCodes,z.1+z.2.2.1 ≤ 16 by decide) z hz
  have fit' : (jointSeries 29 (M.map (setLane 1))).eval 1 < 2^128 := by
    rw [jointEval]
    refine safeLane _ _ ?_ (by simp [M,coldList])
    simp only [M,coldList,span,coldGroups,coldCodes,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,groupOf] at h ⊢
    omega
  change _ ≤ laneWord M 0 x y
  unfold laneWord
  rw [Nat.sub_zero,← jointEval,← jointEval,polynomial_limb _ _ fit,polynomial_limb _ _ fit']
  obtain ⟨z,hz⟩ := relax g
  change jointSeries 29 (M.map (setLane 1)) = _ at hz
  rw [hz,coeff_add]
  exact Nat.le_add_right _ _

#print axioms relaxWord
end SmallLane
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
