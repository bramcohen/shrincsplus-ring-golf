import Uniform2754ChainRadiusProofJointOwnerLedger
import Uniform2754ChainWarmProofTraceFinal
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

open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.GridInvoice
open Bands.Cohorts.ChainRim.Adjusted.Tight.Forward.RoundedRates (Books Correct)
open PhysicalSum.ChainRim.Temperature (Current)

theorem combinedBooks (now : Current) {D : Forward.RoundedRates.Books} (ok : Forward.RoundedRates.Correct D)
    {K : WidthPolicy} {Y : Values} (good : GridInvoice.Accepted D K Y)
    {B : TariffBook} (paid : TariffBookPaid gridUnit B) :
    (∑ i : Fin 26,retainedAt i) ≤ GridInvoice.charge D K Y +
      (∑ i, componentCost B i) + 123/1000 := by
  rw [←componentSum]
  exact GridInvoice.invoice now (familyChecked _ _ paid) ok good

theorem combinedDelta (now : Current) {D : Forward.RoundedRates.Books} (ok : Forward.RoundedRates.Correct D)
    {K : WidthPolicy} {Y : Values} (good : GridInvoice.Accepted D K Y)
    {B : TariffBook} (paid : TariffBookPaid gridUnit B)
    {q : Fin 28 → ℚ} (h : ∀ i, GridInvoice.line D K Y i + componentCost B i ≤ q i) :
    (∑ i : Fin 26,retainedAt i) ≤ 37500834 / 10^9 + (∑ i, q i) + 123/1000 := by
  refine (combinedBooks now ok good paid).trans ?_
  unfold GridInvoice.charge
  rw [add_assoc (37500834 / (10:ℚ)^9),←sum_add_distrib]
  exact add_le_add (add_le_add le_rfl (sum_le_sum fun i _ => h i)) le_rfl
#print axioms combinedDelta
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

