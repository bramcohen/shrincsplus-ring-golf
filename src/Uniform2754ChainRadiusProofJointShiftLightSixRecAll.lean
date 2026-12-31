import Uniform2754ChainRadiusProofJointShiftLightSixShare
import Uniform2754ChainRadiusProofJointShiftLightSixRec16A
import Uniform2754ChainRadiusProofJointShiftLightSixRec16B
import Uniform2754ChainRadiusProofJointShiftLightSixRec16C
import Uniform2754ChainRadiusProofJointShiftLightSixRec32C
import Uniform2754ChainRadiusProofJointShiftLightSixRec64C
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

open WideFinal
namespace Six


set_option maxHeartbeats 100000000
set_option maxRecDepth 65000
set_option Elab.async false

namespace Rec16
theorem valid : ∀ m < 6, TaggedCount 16 (6-m) 6 (fees m) (fees (m+1)) := by
  intro m hm
  interval_cases m
  · exact valid0
  · exact valid1
  · apply (pairCheck_iff 16 4 6 (fees 2) (fees 3) (by decide)).mp
    intro k
    fin_cases k <;> decide +kernel
  · apply (pairCheck_iff 16 3 6 (fees 3) (fees 4) (by decide)).mp
    intro k
    fin_cases k <;> decide +kernel
  · apply (pairCheck_iff 16 2 6 (fees 4) (fees 5) (by decide)).mp
    intro k
    fin_cases k <;> decide +kernel
  · apply (pairCheck_iff 16 1 6 (fees 5) (fees 6) (by decide)).mp
    intro k
    fin_cases k <;> decide +kernel
#print axioms valid
end Rec16

namespace Rec32
theorem valid : ∀ m < 6, TaggedCount 32 (6-m) 6 (fees m) (fees (m+1)) := by
  intro m hm
  interval_cases m
  · exact valid0
  · exact valid1
  · apply (pairCheck_iff 32 4 6 (fees 2) (fees 3) (by decide)).mp
    intro k
    fin_cases k <;> decide +kernel
  · apply (pairCheck_iff 32 3 6 (fees 3) (fees 4) (by decide)).mp
    intro k
    fin_cases k <;> decide +kernel
  · apply (pairCheck_iff 32 2 6 (fees 4) (fees 5) (by decide)).mp
    intro k
    fin_cases k <;> decide +kernel
  · apply (pairCheck_iff 32 1 6 (fees 5) (fees 6) (by decide)).mp
    intro k
    fin_cases k <;> decide +kernel
#print axioms valid
end Rec32

namespace Rec64
theorem valid : ∀ m < 6, TaggedCount 64 (6-m) 6 (fees m) (fees (m+1)) := by
  intro m hm
  interval_cases m
  · exact valid0
  · exact valid1
  · apply (pairCheck_iff 64 4 6 (fees 2) (fees 3) (by decide)).mp
    intro k
    fin_cases k <;> decide +kernel
  · apply (pairCheck_iff 64 3 6 (fees 3) (fees 4) (by decide)).mp
    intro k
    fin_cases k <;> decide +kernel
  · apply (pairCheck_iff 64 2 6 (fees 4) (fees 5) (by decide)).mp
    intro k
    fin_cases k <;> decide +kernel
  · apply (pairCheck_iff 64 1 6 (fees 5) (fees 6) (by decide)).mp
    intro k
    fin_cases k <;> decide +kernel
#print axioms valid
end Rec64
end Six
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius


