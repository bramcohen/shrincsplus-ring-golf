import Uniform2754ChainRadiusProofJointShiftRate
import Uniform2754ChainRadiusProofJointShiftWalker
import Uniform2754ChainRadiusProofJointShiftDeck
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

def forwardRate (unit : ℕ) (E : LossDeck) : Rates := fun i t =>
  if t.val+1 ≤ 2 then 0 else ∑ d : Fin 4, Load.unitCap i *
    collect (Event.width i) (t.val+1) (lanes shelf unit (Event.width i)) (E i (t.val+1) d) 7
      (beginWalk (Event.width i) (t.val+1))

theorem forwardEq (unit : ℕ) (E : LossDeck) :
    forwardRate unit E = singleRate unit E := by
  funext i t
  simp only [forwardRate,singleRate,collectEq _ _ _ _ _ (beginAdds _ _),beginWalk]

def measured (i : Fin 28) :=
  (∑ j, Load.commonPrice j i * forwardRate (2^500) (naturalDeck gridUnit) j i) * 10^6

theorem measuredBound : dutyPrice (naturalDeck gridUnit) ≤ ∑ i,measured i := by
  refine (singleRateBound (unit:=2^500) (by positivity) _ ?_).trans_eq ?_
  · intro i n d b s
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold measured tableCost
  rw [forwardEq,←sum_mul,sum_comm]

theorem warmTotal (now : Current) {D : Forward.RoundedRates.Books}
    (ok : Forward.RoundedRates.Correct D) {K : GridInvoice.WidthPolicy}
    {Y : GridInvoice.Values} (good : GridInvoice.Accepted D K Y) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge D K Y + (∑ i, measured i) + 123/1000 :=
  (GridInvoice.invoice now (naturalChecked (R:=gridUnit) (by decide)) ok good).trans
    (add_le_add (add_le_add le_rfl measuredBound) le_rfl)

theorem checkedDelta (now : Current) {D : Forward.RoundedRates.Books}
    (ok : Forward.RoundedRates.Correct D) {K : GridInvoice.WidthPolicy}
    {Y : GridInvoice.Values} (good : GridInvoice.Accepted D K Y) (δ : Fin 28 → ℚ)
    (verified : ∀ i, measured i ≤ surveyReference i + δ i) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge D K Y +
      (113023461225 / 10^9 + ∑ i, δ i) + 123/1000 := by
  refine (warmTotal now ok good).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  rw [←surveySum,←sum_add_distrib]
  exact sum_le_sum fun i _ => verified i
#print axioms warmTotal
#print axioms checkedDelta
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

