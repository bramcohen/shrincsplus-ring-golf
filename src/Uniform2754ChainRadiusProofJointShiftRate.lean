import Uniform2754ChainRadiusProofJointShiftPass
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



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000

def singleRate (unit : ℕ) (E : LossDeck) : Rates := fun i t =>
  if t.val+1 ≤ 2 then 0 else ∑ d : Fin 4, Load.unitCap i *
    rootMix (Event.width i) (t.val+1)
      (fun j => singleCost (Event.width i) (t.val+1)
        (lanes shelf unit (Event.width i)) (E i (t.val+1) d) 7 ⟨⟨j,0,0,0⟩,0,0,0⟩)

theorem singleRateBound {unit : ℕ} (hu : 0 < unit)
    (E : LossDeck) (nn : ∀ i n d b s,0 ≤ E i n d b s) :
    dutyPrice E ≤ tableCost (singleRate unit E) * 10^6 := by
  unfold dutyPrice
  rw [←sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  have e : (∑ j ∈ secondaryBands,tableCost (lossRate (restricted j E))) =
      tableCost (fun i t => ∑ j ∈ secondaryBands,lossRate (restricted j E) i t) := by
    unfold tableCost
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun t _ => (mul_sum ..).symm
  rw [e]
  apply tableMono
  intro i t
  unfold singleRate lossRate
  by_cases low : t.val+1 ≤ 2
  · simp [low]
  simp only [if_neg low]
  rw [sum_comm]
  apply sum_le_sum
  intro d _
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos i)
  refine rootMany secondaryBands _ _ (fun j => lossInitial _ _ _ (restricted j E i (t.val+1) d)) _
    (fun j hj => ?_)
  have ready := ledger allRanks HistU16B8N1.checked hu (Event.width i) (t.val+1) (by omega)
  exact singleUpper ready (E i (t.val+1) d) (nn _ _ _) secondaryBands 7
    (s:=⟨⟨j,0,0,0⟩,0,0,0⟩) (by simp [Sound,Counts.size,hj])

#print axioms singleRateBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

