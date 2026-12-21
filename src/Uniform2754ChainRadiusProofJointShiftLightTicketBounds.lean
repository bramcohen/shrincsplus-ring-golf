import Uniform2754ChainRadiusProofJointShiftLightTotal

/-! UNTESTED. A separate ticket certificate for each width and digit suffices
for one subtotal. The aggregation does not unfold any ticket evaluator. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open scoped Classical
noncomputable section

namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Paired.RapidRank
namespace Later

def ticketSubtotal (t : Fin 28) (U : Fin 3 → Fin 4 → ℚ) : ℚ :=
  (∑ i : Fin 3, Load.commonPrice i t * (∑ d, Load.unitCap i * U i d)) * 10^6

theorem subtotal_of_ticket_bounds (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ)
    (U : Fin 3 → Fin 4 → ℚ) (cap : ℚ)
    (tickets : 2 < t.val+1 → ∀ i d,
      finalTicket D gridUnit i (t.val+1) (H i t).1 (H i t).2 d p ≤ U i d)
    (small : t.val+1 ≤ 2 → 0 ≤ cap)
    (total : 2 < t.val+1 → ticketSubtotal t U ≤ cap) :
    subtotal D H t p ≤ cap := by
  unfold subtotal
  split
  · exact small (by assumption)
  · have ht : 2 < t.val+1 := by omega
    refine le_trans ?_ (total ht)
    unfold ticketSubtotal
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
      (by unfold Load.commonPrice Load.common; positivity)
    exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (tickets ht i d) (Load.capPos i)

#print axioms subtotal_of_ticket_bounds
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
