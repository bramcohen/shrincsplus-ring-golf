import Uniform2754ChainRadiusProofJointShiftLightJoined
import Uniform2754ChainRadiusProofJointShiftLightDueJoin
import Uniform2754ChainRadiusProofJointShiftLightDueComplete
import Uniform2754ChainRadiusProofJointShiftLightFourSeal
import Uniform2754ChainRadiusProofJointShiftLightFourPaid
import Uniform2754ChainRadiusProofJointShiftLightFourDaily16
import Uniform2754ChainRadiusProofJointShiftLightFourDaily32
import Uniform2754ChainRadiusProofJointShiftLightFourDaily64
import Uniform2754ChainRadiusProofJointShiftLightSumReceipt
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




open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)


open WideFinal


section
theorem fourMenus : SmallMenus 4 liveLimit pendingLimit := by
  refine ⟨by decide,by decide,fun d b m r h => frontFour r d b m h,?_,?_⟩
  · intro d w s m hm hs hx hw
    exact sealedLive d w s m hm hs hx (by omega)
  intro d w s m hm hs hx hw hl
  exact dueLiveBound d w s m (allFrontDue d m hm) allRearDue (by omega) (by omega) (by omega)

def counters4 : Fin 3 → Counter := ![FourRec16.fees,FourRec32.fees,FourRec64.fees]
def plans4 : Fin 3 → Fin 8 → ℕ := ![FourRec16.ceilings,FourRec32.ceilings,FourRec64.ceilings]

theorem prices4 : ∀ i : Fin 3, SmallOK.WidthBound 3 i (counters4 i) (firstPrice fourSeed) (plans4 i) := by
  intro i
  fin_cases i
  · exact ⟨readyInvoice fourMenus fourEntry 0 _ rfl FourRec16.valid,FourRec16.pay⟩
  · exact ⟨readyInvoice fourMenus fourEntry 1 _ rfl FourRec32.valid,FourRec32.pay⟩
  · exact ⟨readyInvoice fourMenus fourEntry 2 _ rfl FourRec64.valid,FourRec64.pay⟩

theorem paidJoinedFour : joined 3 ≤ fiveReference 3 + 218503518/10^9 := by
  change (∑ p ∈ range 8, subtotal grid settings4 3 p) ≤ _
  have eq : ∀ i,settings4 i 3 = (1,1) := by intro i;fin_cases i <;> rfl
  refine (SmallOK.bill 3 settings4 eq counters4 (fun _ => firstPrice fourSeed) plans4 prices4).trans ?_
  decide +kernel

theorem paidFour : measured 3 ≤ 218504281/10^9 := by
  refine (joinedBound 3).trans (paidJoinedFour.trans ?_)
  decide +kernel

#print axioms paidJoinedFour
#print axioms paidFour
end

theorem prices4Once : ∀ i : Fin 3, MergedOK.WidthBound 3 i (counters4 i) (firstPrice fourSeed) (plans4 i) := by
  intro i
  fin_cases i
  · exact ⟨MergedOK.readyInvoice fourMenus fourEntry 0 _ rfl FourRec16.valid,FourRec16.pay⟩
  · exact ⟨MergedOK.readyInvoice fourMenus fourEntry 1 _ rfl FourRec32.valid,FourRec32.pay⟩
  · exact ⟨MergedOK.readyInvoice fourMenus fourEntry 2 _ rfl FourRec64.valid,FourRec64.pay⟩

theorem paidJoinedFourOnce : joined 3 ≤ fiveReference 3 + 54625308/10^9 := by
  change (∑ p ∈ range 8, subtotal grid settings4 3 p) ≤ _
  have eq : ∀ i,settings4 i 3 = (1,1) := by intro i;fin_cases i <;> rfl
  refine (MergedOK.bill 3 settings4 eq counters4 (fun _ => firstPrice fourSeed) plans4 prices4Once).trans ?_
  decide +kernel

theorem paidFourOnce : measured 3 ≤ 54626071/10^9 := by
  refine (joinedBound 3).trans (paidJoinedFourOnce.trans ?_)
  decide +kernel

#print axioms paidJoinedFourOnce
#print axioms paidFourOnce
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
