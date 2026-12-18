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
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 65000
def fees : Counter
  | 0 => fourSeed
  | 1 => readCount 0xf9ba7c8f9310000000000000f93ddfa5bd20f1a554f703b0f8a6b7bd6d20f0bead776f70f6397ec177b0ecac90557a60f0aac973463
  | 2 => readCount 0x13330fb72e70000000000000132aaac684ad12aae72dfda1131a718ae5aa129b78de6ae012ebed29d3771253943df74012939387a361
  | 3 => readCount 0x17e2345406dd00000000000017d39385dd771753bd7f955417c2dfc1c4861743db32590f179a1abf29d516fb2df1ab48173b483afe04
  | 4 => readCount 0x1c0a9d0e79e20000000000001c021576a0931b8229925fb11beb452d4ee61b722c4088f61bc25b8a1dad1b23716dd69c1b6393d0e060
  | 5 => readCount 0x2012faddccab000000000000200a5e562b8e1f8a7450482a1ff3b38d4ad71f7a748ce9d41fcaa950c3701f2bdd34bd0d1f72027b6bb2
  | 6 => readCount 0x23ba765659c300000000000023abcc9ada23000000000000239ae4ea60f8000000000000236a1c077eba000000000000000000000000
  | _ => fun _ _ => 0
theorem valid0 : CountChecked 16 6 4 (fees 0) (fees 1) := by
  unfold CountChecked
  decide +kernel
theorem valid1 : CountChecked 16 5 4 (fees 1) (fees 2) := by
  unfold CountChecked
  decide +kernel
theorem valid2 : CountChecked 16 4 4 (fees 2) (fees 3) := by
  unfold CountChecked
  decide +kernel
theorem valid3 : CountChecked 16 3 4 (fees 3) (fees 4) := by
  unfold CountChecked
  decide +kernel
theorem valid4 : CountChecked 16 2 4 (fees 4) (fees 5) := by
  unfold CountChecked
  decide +kernel
theorem valid5 : CountChecked 16 1 4 (fees 5) (fees 6) := by
  unfold CountChecked
  decide +kernel
theorem valid : ∀ m < 6, CountChecked 16 (6-m) 4 (fees m) (fees (m+1)) := by
  intro m hm
  interval_cases m
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
#print axioms valid
end FourRec16
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

