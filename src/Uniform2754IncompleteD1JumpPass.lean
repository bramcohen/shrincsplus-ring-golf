import Uniform2754IncompleteD1JumpFirst
import Uniform2754IncompleteD1JumpUnits
import Uniform2754IncompleteD1FirstMatrix

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
open _root_.Uniform2754.SideEval.Wide.Thinning (mass)
set_option Elab.async false

theorem jumpPaidSum {table : ℕ → ℕ} (ok : jumpTest table 33 = true) {r : Row}
    (lo : 1 < r.width) (hi : r.width ≤ 64) (hq : r.lanes ≤ 28)
    (short : r.last ≤ 27) (last : 4 ≤ r.last) (f : State → ℚ) {k : ℕ}
    (hk : k ≤ r.lanes) (room : jumpRoom r.width r.lanes k) :
    (∑ j ∈ range (k+1), (firstPaid r k j : ℚ) * jumpSteps r f 2 (firstTarget r k j)) =
      ∑ i ∈ range 29,
        (digit 576 i (jumpPaidWord table r.width r.lanes k) : ℚ) / 2^132 * f (jumpOut r k i) := by
  have entry (j : ℕ) (hj : j ∈ range (k+1)) :
      (firstPaid r k j : ℚ) * jumpSteps r f 2 (firstTarget r k j) =
      ∑ i ∈ range 29,
        (↑(quietPaid r.width r.lanes k j * jumpCoeff 2 j (quietBit 0 k 0 j) 0 0 i) : ℚ) /
          2^132 * f (jumpOut r k i) := by
    by_cases h : k = 0
    · simp [h,firstPaid,quietPaid]
    rw [jumpFirstValue lo hi hq short last f k j (Nat.pos_of_ne_zero h)
      ((Nat.le_of_lt_succ (mem_range.mp hj)).trans (hk.trans hq)),jumpDot,sum_div,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Nat.cast_mul,show quietExponent 2 = 132 by decide,
      show firstPaid r k j = quietPaid r.width r.lanes k j by rfl]
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [sum_congr rfl entry,sum_comm]
  apply sum_congr rfl
  intro i mem
  rw [jumpPaidDigit ok room (hk.trans hq) i (Nat.le_of_lt_succ (mem_range.mp mem)),
    Nat.cast_sum,sum_div,sum_mul]

def jumpFields (table : ℕ → ℕ) (r : Row) (k : ℕ) :=
  jumpUnits r.lanes (jumpPaidWord table r.width r.lanes k)

theorem jumpPass {table : ℕ → ℕ} (ok : jumpTest table 33 = true) {r : Row}
    (lo : 1 < r.width) (hi : r.width ≤ 64) (hq : r.lanes ≤ 28)
    (short : r.last ≤ 27) (last : 4 ≤ r.last) (f : State → ℚ) (nn : ∀ s, 0 ≤ f s)
    (room : ∀ k ≤ r.lanes, jumpRoom r.width r.lanes k) :
    firstEval r (jumpSteps r f 2) ≤
      matrixEval r.lanes (r.lanes+1) (jumpOut r) (jumpFields table r) f := by
  unfold firstEval matrixEval
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro k mem
  have hk := Nat.le_of_lt_succ (mem_range.mp mem)
  rw [jumpPaidSum ok lo hi hq short last f hk (room k hk)]
  refine le_trans (le_of_eq (sum_subset (range_mono (Nat.succ_le_succ hq)) ?_).symm)
    (sum_le_sum ?_)
  · intro i hi' out
    have gt : k < i := by have := mt mem_range.mpr out; omega
    rw [jumpAbove ok (room k hk) (hk.trans hq) (Nat.le_of_lt_succ (mem_range.mp hi')) gt,
      Nat.cast_zero,zero_div,zero_mul]
  intro i hi'
  apply mul_le_mul_of_nonneg_right _ (nn _)
  rw [div_le_iff₀ (by positivity),mul_comm _ ((2:ℚ)^132)]
  exact_mod_cast jumpUnitsBound (Nat.le_of_lt_succ (mem_range.mp hi'))
    (jumpPaidWord table r.width r.lanes k)

#print axioms jumpPass
#print axioms jumpPaidSum
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
