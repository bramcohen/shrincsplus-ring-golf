import Uniform2754ChainRadiusProofJointShiftWarm
import Uniform2754ChainRadiusProofJointShiftLite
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


/-- Rounded comparison values in billionths. Cost comparisons are separate premises. -/
def surveyReference (i : Fin 28) : ℚ :=
  (([0, 0, 5, 763, 19844, 232208, 1668988, 8457475, 32800262, 100876836, 261907498, 599522178, 1179993904, 2120126021, 3287601868, 4575089205, 5847996127, 7259493009, 8435563589, 9511616259, 10439136468, 10622753497, 9710868515, 9427415206, 8954633011, 6904731505, 7868366926, 5872590058] : List ℕ)[i.val]! : ℚ)/10^9

theorem surveySum : (∑ i, surveyReference i) = 113023461225 / 10^9 := by
  norm_num [Fin.sum_univ_succ,surveyReference]

theorem surveyTotal {B : TariffBook} (paid : TariffBookPaid gridUnit B)
    (δ : Fin 28 → ℚ) (verified : ∀ i, componentCost B i ≤ surveyReference i + δ i)
    (residual : (∑ i, δ i) ≤ 4555444775 / 10^9)
    {unit : ℕ} (hu : 0 < unit) :
    (∑ i : Fin 26, retainedAt i) ≤ directPrice unit (fun _ q d => directWord q d)
      + target + 123/1000 := by
  refine (bookRetain B paid hu).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  refine (sum_le_sum (s:=univ) (fun i _ => verified i)).trans ?_
  rw [sum_add_distrib,surveySum]
  exact (add_le_add le_rfl residual).trans (by norm_num [target])

theorem surveyFinal (δ : Fin 28 → ℚ)
    (verified : ∀ i, componentCost (oneBook gridUnit) i ≤ surveyReference i + δ i)
    (residual : (∑ i, δ i) ≤ 4555444775 / 10^9)
    {unit : ℕ} (hu : 0 < unit) :
    (∑ i : Fin 26, retainedAt i) ≤ directPrice unit (fun _ q d => directWord q d)
      + target + 123/1000 :=
  surveyTotal (onePaid (by decide)) δ verified residual hu

open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)

theorem surveyCombined (now : Current) {D : Forward.RoundedRates.Books}
    (ok : Forward.RoundedRates.Correct D) {K : GridInvoice.WidthPolicy}
    {Y : GridInvoice.Values} (good : GridInvoice.Accepted D K Y)
    {B : TariffBook} (paid : TariffBookPaid gridUnit B)
    (δ : Fin 28 → ℚ)
    (verified : ∀ i, componentCost B i ≤ surveyReference i + δ i) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge D K Y +
      (113023461225 / 10^9 + ∑ i, δ i) + 123/1000 := by
  refine (combinedBooks now ok good paid).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  rw [← surveySum,←sum_add_distrib]
  exact sum_le_sum fun i _ => verified i

#print axioms surveyCombined
#print axioms surveySum
#print axioms surveyFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
