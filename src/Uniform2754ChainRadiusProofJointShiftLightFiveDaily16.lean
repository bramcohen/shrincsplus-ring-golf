import Uniform2754ChainRadiusProofJointShiftLightFiveParts
import Uniform2754ChainRadiusProofJointShiftLightFiveDaily16C
import Uniform2754ChainRadiusProofJointShiftLightFiveRec16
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


open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)


namespace FiveRec16
def parts6 : Fin 6 → ℕ := ![10, 1338023786598894, 171374215676144, 2352803491198, 9423054650, 11791606]
theorem part6_0 : PackedDays.part 4 0 fees 6 0 ≤ (parts6 0:ℚ)/10^15 := by decide +kernel
theorem part6_1 : PackedDays.part 4 0 fees 6 1 ≤ (parts6 1:ℚ)/10^15 := by decide +kernel
theorem part6_2 : PackedDays.part 4 0 fees 6 2 ≤ (parts6 2:ℚ)/10^15 := by decide +kernel
theorem part6_3 : PackedDays.part 4 0 fees 6 3 ≤ (parts6 3:ℚ)/10^15 := by decide +kernel
theorem part6_4 : PackedDays.part 4 0 fees 6 4 ≤ (parts6 4:ℚ)/10^15 := by decide +kernel
theorem part6_5 : PackedDays.part 4 0 fees 6 5 ≤ (parts6 5:ℚ)/10^15 := by decide +kernel
theorem day6 : ticket 6 ≤ (ceilings 6:ℚ)/10^9 := by 
  refine PackedDays.combine 4 0 fees finalPiece 6 (by decide) (by decide) parts6 (ceilings 6) ?_ (by decide +kernel)
  intro k
  fin_cases k
  · exact part6_0
  · exact part6_1
  · exact part6_2
  · exact part6_3
  · exact part6_4
  · exact part6_5

theorem day7 : ticket 7 ≤ (ceilings 7:ℚ)/10^9 := by decide +kernel
theorem pay : ∀ p : Fin 8, SmallOK.scaled 4 0 fees finalPiece p.val ≤ (ceilings p:ℚ)/10^9 := by
  intro p
  refine (PackedDays.scopedLe _ _ _ _ _).trans ?_
  fin_cases p
  · exact day0
  · exact day1
  · exact day2
  · exact day3
  · exact day4
  · exact day5
  · exact day6
  · exact day7
#print axioms pay
end FiveRec16
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
