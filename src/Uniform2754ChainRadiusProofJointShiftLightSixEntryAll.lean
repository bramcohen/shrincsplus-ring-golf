import Uniform2754ChainRadiusProofJointShiftLightSixEntry0
import Uniform2754ChainRadiusProofJointShiftLightSixEntryRest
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

namespace TaggedOK
open WideFinal.SmallLane
set_option maxHeartbeats 35000000
set_option Elab.async false
theorem sixEntry : ReadyEnd 6 ceiling6 sixSeed := by
  intro off w hw
  by_cases h : w.k<5
  · have eq : endCell w.k off := by
      generalize w.k=k at h ⊢
      interval_cases k <;> cases off
      · exact closed00
      · exact closed01
      · exact closed10
      · exact closed11
      · exact closed20
      · exact closed21
      · exact closed30
      · exact closed31
      · exact closed40
      · exact closed41
    unfold tagged valid at hw
    refine (fewLe off w).trans ?_
    exact eq ⟨w.x,by omega⟩ ⟨w.y,by omega⟩ ⟨w.z,by omega⟩ ⟨w.ty,by omega⟩ ⟨w.tz,by omega⟩
      hw.1 hw.2.2.2.2.2.1 hw.2.2.2.2.2.2
  unfold rowCharge
  rw [sumTo_eq]
  refine le_trans (b:=0) (le_of_eq (sum_eq_zero fun x _ => ?_)) (Nat.zero_le _)
  unfold collectRow
  dsimp only
  rw [if_neg (by omega)]

#print axioms sixEntry
end TaggedOK
end Six
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius


