import Uniform2754ChainRadiusProofJointShiftLightPerWidth16
import Uniform2754ChainRadiusProofJointShiftLightPerWidth32
import Uniform2754ChainRadiusProofJointShiftLightPerWidth64
import Uniform2754ChainRadiusProofJointShiftLightJoined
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
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)
namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later




open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)

def wholeThree : Fin 3 → Counter := ![Quote16.fees,Quote32.fees,Quote64.fees]

theorem allCounters : ∀ i : Fin 3,verifiedCounter i (wholeThree i) := by
  intro i
  fin_cases i
  · exact Quote16.ready
  · exact Quote32.ready
  · exact Quote64.ready

theorem paidCounters : ∀ i : Fin 3, DailyProof i (wholeThree i) := by
  intro i
  fin_cases i
  · exact Quote16.priced
  · exact Quote32.priced
  · exact Quote64.priced

theorem paidThree : measured 2 ≤ 350957700/10^9 :=
  allPaidThree wholeThree allCounters paidCounters

theorem paidJoinedThree : joined 2 ≤ fiveReference 2 + 350957695/10^9 := by
  change (∑ p ∈ range 8, subtotal grid settings3 2 p) ≤ _
  have budget : (∑ i : Fin 3, perWidth i (wholeThree i)) ≤ fiveReference 2 + 350957695/10^9 := by
    refine le_trans (b:=∑ i : Fin 3,∑ p ∈ range 8,(planThree i.val p:ℚ)/10^9) ?_ ?_
    · refine sum_le_sum fun i _ => ?_
      rw [perWidthEq]
      exact sum_le_sum fun p hp => paidCounters i ⟨p,mem_range.mp hp⟩
    decide +kernel
  refine le_trans ?_ budget
  unfold perWidth
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  unfold subtotal
  rw [if_neg (by decide),sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by norm_num)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => ?_)
    (by unfold Load.commonPrice Load.common;positivity)
  have e : settings3 i 2 = (1,1) := by fin_cases i <;> rfl
  rw [e]
  exact mul_le_mul_of_nonneg_left (priceThreeLe i _ (allCounters i) d p) (Load.capPos i)


#print axioms paidThree
#print axioms paidJoinedThree
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
