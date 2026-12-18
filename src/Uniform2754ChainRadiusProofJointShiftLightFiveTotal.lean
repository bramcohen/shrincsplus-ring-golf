import Uniform2754ChainRadiusProofJointShiftLightFiveResolve
import Uniform2754ChainRadiusProofJointShiftLightSumReceipt
import Uniform2754ChainRadiusProofJointShiftLightJoined
import Uniform2754ChainRadiusProofJointShiftLightFiveSeal
import Uniform2754ChainRadiusProofJointShiftLightFiveDaily16
import Uniform2754ChainRadiusProofJointShiftLightFiveDaily32
import Uniform2754ChainRadiusProofJointShiftLightFiveDaily64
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


open WideFinal


namespace FiveCandidate
def counters5 : Fin 3 → Counter := ![FiveRec16.fees,FiveRec32.fees,FiveRec64.fees]
def plans5 : Fin 3 → Fin 8 → ℕ := ![FiveRec16.ceilings,FiveRec32.ceilings,FiveRec64.ceilings]

theorem prices5 : ∀ i : Fin 3, TaggedOK.WidthBound 4 i (counters5 i) (firstPrice fiveSeed) (plans5 i) := by
  intro i
  fin_cases i
  · exact ⟨TaggedOK.readyInvoice (fiveMenus completeFront5 completeRear5) fiveEntry 0 _ rfl FiveRec16.valid,FiveRec16.pay⟩
  · exact ⟨TaggedOK.readyInvoice (fiveMenus completeFront5 completeRear5) fiveEntry 1 _ rfl FiveRec32.valid,FiveRec32.pay⟩
  · exact ⟨TaggedOK.readyInvoice (fiveMenus completeFront5 completeRear5) fiveEntry 2 _ rfl FiveRec64.valid,FiveRec64.pay⟩

theorem paidJoinedFive : joined 4 ≤ fiveReference 4 + 976915953/10^9 := by
  change (∑ p ∈ range 8, subtotal grid settings5 4 p) ≤ _
  have eq : ∀ i,settings5 i 4 = (1,1) := by intro i;fin_cases i <;> rfl
  refine (TaggedOK.bill 4 settings5 eq counters5 (fun _ => firstPrice fiveSeed) plans5 (prices5)).trans ?_
  decide +kernel

theorem paidFive : measured 4 ≤ 976935797/10^9 := by
  refine (joinedBound 4).trans ((paidJoinedFive).trans ?_)
  decide +kernel

#print axioms paidJoinedFive
#print axioms paidFive
end FiveCandidate
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
