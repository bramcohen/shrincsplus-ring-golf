import Uniform2754ChainRadiusProofJointShiftLightSmallTotal
import Uniform2754ChainRadiusProofJointShiftLightFourSeed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
section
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
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later


open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)


namespace FourRec32
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 65000
def fees : Counter
  | 0 => fourSeed
  | 1 => readCount 0xf9ba7c8f9310000000000000f93ddfa5bd20f1a554f703b0f8a6b7bd6d20f0bead776f70f6397ec177b0ecac90557a60f0aac973463
  | 2 => readCount 0x13330fb72e70000000000000132aaac684ad12aae72dfda1131a718ae5aa129b78de6ae012ebed29d3771253943df74012939387a361
  | 3 => readCount 0x1802836b21af00000000000017fa09ea9bdb177a21d8788717e346df6e94176a32c69d4e17ba664072f3171ba0048cb0175bbdfcfbb5
  | 4 => readCount 0x1c4b65bbd8f90000000000001c42b57881611bc2cf9c452c1c322023e2ff1bb2d3183d311c031090c67c1b6a3ce7184c1baa5340ceee
  | 5 => readCount 0x207a35550e86000000000000206b82aae3e01feba33d7fd9205abe3226b01fdba3975ceb202bf1cbb48f1f92dd10706b1fd2fa870e9d
  | 6 => readCount 0x244214961be60000000000002433484912d400000000000024229627e17500000000000023f29477c4ba000000000000000000000000
  | _ => fun _ _ => 0
theorem valid0 : CountChecked 32 6 4 (fees 0) (fees 1) := by
  unfold CountChecked
  decide +kernel
theorem valid1 : CountChecked 32 5 4 (fees 1) (fees 2) := by
  unfold CountChecked
  decide +kernel
theorem valid2 : CountChecked 32 4 4 (fees 2) (fees 3) := by
  unfold CountChecked
  decide +kernel
theorem valid3 : CountChecked 32 3 4 (fees 3) (fees 4) := by
  unfold CountChecked
  decide +kernel
theorem valid4 : CountChecked 32 2 4 (fees 4) (fees 5) := by
  unfold CountChecked
  decide +kernel
theorem valid5 : CountChecked 32 1 4 (fees 5) (fees 6) := by
  unfold CountChecked
  decide +kernel
theorem valid : ∀ m < 6, CountChecked 32 (6-m) 4 (fees m) (fees (m+1)) := by
  intro m hm
  interval_cases m
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
#print axioms valid
end FourRec32
end Later
end Reuse
end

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
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later


open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)


namespace FourRec32
def ceilings : Fin 8 → ℕ := ![25055, 165600, 395048, 863840, 1615068, 3559133, 5636821, 0]
def finalPiece : Marked → ℕ := fun s => fourSeed true (Paired.Duty.start s).k
def ticket (p : Fin 8) := SmallOK.scaled 3 1 fees finalPiece p.val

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
theorem pay : ∀ p : Fin 8, SmallOK.scaled 3 1 fees finalPiece p.val ≤ (ceilings p:ℚ)/10^9 := by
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
end FourRec32
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
