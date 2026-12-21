import Uniform2754LightRootFees
import Uniform2754ChainRadiusProofJointShiftLightTicketBounds

/-! UNTESTED. Convert natural fee bounds to the twelve rational ticket
bounds for one subtotal, retaining the distinct divisor at the root. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section

namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Paired.RapidRank
namespace Later
set_option maxHeartbeats 2600000

def ticketDivisor (R : ℕ) (i : Fin 3) (q p : ℕ) : ℕ :=
  if p = 7 then (Event.width i)^q * deckUnit R i q 0
  else if p = 0 then 2^192 * deckUnit R i q 7
  else 2^192 * deckUnit R i q ⟨7-p, by omega⟩

/-- The root and intermediate premises accept the conclusions of
finalRoot_le_of_fees and finalStage_le_of_fees respectively. -/
def TicketFees (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (p N : ℕ) : Prop :=
  if p = 7 then
    ∃ B : ℕ → ℕ, (∀ l ∈ range (q+1), finalRoot R i q d l ≤ B l) ∧
      (∑ l ∈ range (q+1), q.choose l * ((Event.width i-1)^(q-l) * B l)) ≤ N
  else if p = 0 then
    ∃ B : Marked → ℕ, (∀ s ∈ allMarked q, fast 5 R i q d false true (Paired.Duty.start s) ≤ B s) ∧
      (∑ s ∈ allMarked q, prescribed D (Event.width i) q e t 6 s * B s) ≤ N
  else
    let b : Fin 11 := ⟨7-p, by omega⟩
    let v := prescribed D (Event.width i) q e t (b.val-1)
    finalStage R i q d b (encodeYoung q v) ≤ N

theorem finalTicket_le_of_fees (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4)
    (p N : ℕ) (fees : TicketFees D R i q e t d p N) :
    finalTicket D R i q e t d p ≤ (N : ℚ) / (ticketDivisor R i q p : ℚ) := by
  unfold TicketFees at fees
  unfold finalTicket ticketDivisor
  by_cases h7 : p = 7
  · simp only [if_pos h7] at fees ⊢
    obtain ⟨B,hB,total⟩ := fees
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_trans ?_ total)) (Nat.cast_nonneg _)
    exact sum_le_sum fun l hl => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hB l hl))
  simp only [if_neg h7] at fees ⊢
  by_cases h0 : p = 0
  · simp only [if_pos h0] at fees ⊢
    obtain ⟨B,hB,total⟩ := fees
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_trans ?_ total)) (Nat.cast_nonneg _)
    exact sum_le_sum fun s hs => Nat.mul_le_mul_left _ (hB s hs)
  simp only [if_neg h0] at fees ⊢
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr fees) (Nat.cast_nonneg _)

theorem subtotal_of_ticket_fees (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ)
    (N : Fin 3 → Fin 4 → ℕ) (cap : ℚ)
    (fees : 2 < t.val+1 → ∀ i d,
      TicketFees D gridUnit i (t.val+1) (H i t).1 (H i t).2 d p (N i d))
    (small : t.val+1 ≤ 2 → 0 ≤ cap)
    (total : 2 < t.val+1 → ticketSubtotal t
      (fun i d => (N i d : ℚ) / (ticketDivisor gridUnit i (t.val+1) p : ℚ)) ≤ cap) :
    subtotal D H t p ≤ cap :=
  subtotal_of_ticket_bounds D H t p
    (fun i d => (N i d : ℚ) / (ticketDivisor gridUnit i (t.val+1) p : ℚ)) cap
    (fun ht i d => finalTicket_le_of_fees _ _ _ _ _ _ _ _ _ (fees ht i d)) small total

#print axioms finalTicket_le_of_fees
#print axioms subtotal_of_ticket_fees
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
