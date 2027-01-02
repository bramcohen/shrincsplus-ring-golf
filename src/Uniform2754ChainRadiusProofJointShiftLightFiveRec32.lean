import Uniform2754ChainRadiusProofJointShiftLightFiveRec32A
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
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later


open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)


namespace FiveRec32
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 65000
section
theorem valid1 : TaggedCount 32 5 5 (fees 1) (fees 2) := by
  unfold TaggedCount
  intro k
  fin_cases k <;> decide +kernel
theorem valid2 : TaggedCount 32 4 5 (fees 2) (fees 3) := by
  unfold TaggedCount
  intro k
  fin_cases k <;> decide +kernel
#print axioms valid2
end

theorem valid3 : TaggedCount 32 3 5 (fees 3) (fees 4) := by
  unfold TaggedCount
  intro k
  fin_cases k <;> decide +kernel
theorem valid4 : TaggedCount 32 2 5 (fees 4) (fees 5) := by
  unfold TaggedCount
  intro k
  fin_cases k <;> decide +kernel
theorem valid5 : TaggedCount 32 1 5 (fees 5) (fees 6) := by
  unfold TaggedCount
  intro k
  fin_cases k <;> decide +kernel
theorem valid : ∀ m < 6, TaggedCount 32 (6-m) 5 (fees m) (fees (m+1)) := by
  intro m hm
  interval_cases m
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
#print axioms valid
end FiveRec32
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
