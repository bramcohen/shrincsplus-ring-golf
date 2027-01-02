import Uniform2754ChainRadiusProofJointShiftForwardPrice
import Uniform2754ChainRadiusProofJointShiftDeck
import Uniform2754ChainRadiusProofJointShiftInvoice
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

