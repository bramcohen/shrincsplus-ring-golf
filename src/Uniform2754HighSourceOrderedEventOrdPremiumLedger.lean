import Uniform2754HighSourceOrderedEventOrdPremiumScale

/-! Rational allowances for the block comparison. These constants round
the numerical scan up. The arithmetic here does not certify the scan. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Millionths of the reference charge, after pooling the missing sets. -/
def allowance (u j b : ℕ) (R : Finset (Fin 4)) : ℚ :=
  if cutoffCell u j ∧ b = firstQ j then
    if suffixDays R then 1944617/1000000 else 3541490/1000000
  else 1

theorem allowance_le (u j b : ℕ) (R : Finset (Fin 4)) :
    allowance u j b R ≤ blockScale u j b R := by
  unfold allowance blockScale
  split_ifs <;> decide +kernel

/-- A comparison of integer upper and lower certificates suffices.
The two input prices must be in the same positive units. -/
theorem allowance_apply (u j b : ℕ) (R : Finset (Fin 4))
    {cost ref unit : ℚ} {upper lower : ℕ} (hu : 0 < unit)
    (hcost : cost ≤ upper * unit) (href : lower * unit ≤ ref)
    (hcheck : (upper : ℚ) ≤ allowance u j b R * lower) :
    cost ≤ blockScale u j b R * ref := by
  have hs : 0 ≤ blockScale u j b R := zero_le_one.trans (scale_pos u j b R)
  calc
    cost ≤ upper * unit := hcost
    _ ≤ (blockScale u j b R * lower) * unit :=
      mul_le_mul_of_nonneg_right (hcheck.trans
        (mul_le_mul_of_nonneg_right (allowance_le u j b R) (Nat.cast_nonneg _))) hu.le
    _ ≤ blockScale u j b R * ref := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left href hs

#print axioms allowance_apply
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
