import Uniform2754ChainRadiusProofJointShiftLightSmallTotal
import Uniform2754ChainRadiusProofJointShiftLightFourRec16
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


namespace FourRec16
def ceilings : Fin 8 → ℕ := ![482841, 3190755, 7592047, 16461242, 30052924, 62081180, 86269906, 0]
def finalPiece : Marked → ℕ := fun s => fourSeed true (Paired.Duty.start s).k
def ticket (p : Fin 8) := SmallOK.scaled 3 0 fees finalPiece p.val

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 60000

theorem day0 : ticket 0 ≤ (ceilings 0:ℚ)/10^9 := by decide +kernel
theorem day1 : ticket 1 ≤ (ceilings 1:ℚ)/10^9 := by decide +kernel
theorem day2 : ticket 2 ≤ (ceilings 2:ℚ)/10^9 := by decide +kernel
theorem day3 : ticket 3 ≤ (ceilings 3:ℚ)/10^9 := by decide +kernel
theorem day4 : ticket 4 ≤ (ceilings 4:ℚ)/10^9 := by decide +kernel
theorem day5 : ticket 5 ≤ (ceilings 5:ℚ)/10^9 := by decide +kernel
theorem day6 : ticket 6 ≤ (ceilings 6:ℚ)/10^9 := by decide +kernel
theorem day7 : ticket 7 ≤ (ceilings 7:ℚ)/10^9 := by decide +kernel
theorem pay : ∀ p : Fin 8, SmallOK.scaled 3 0 fees finalPiece p.val ≤ (ceilings p:ℚ)/10^9 := by
  intro p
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
end FourRec16
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
