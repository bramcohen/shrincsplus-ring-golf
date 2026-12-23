import Uniform2754IncompleteD1Pascal
import Uniform2754IncompleteD1TaylorRows

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide.Thinning
open _root_.Uniform2754.SideEval.Wide (digit)

theorem binomialLong {k q : ℕ} (le : k ≤ q) (f : ℕ → ℚ) :
    binomial k f = ∑ j ∈ range (q+1), (k.choose j : ℚ) * f j := by
  unfold binomial
  apply sum_subset (range_mono (Nat.succ_le_succ le))
  intro j _ miss
  rw [mem_range] at miss
  rw [Nat.choose_eq_zero_of_lt (by omega : k < j),Nat.cast_zero,zero_mul]

theorem thinDot (q : ℕ) (m : ℕ → ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ range (q+1), (m k : ℚ) * binomial k f =
      ∑ j ∈ range (q+1), (thin q m j : ℚ) * f j := by
  unfold thin
  simp only [Nat.cast_sum,Nat.cast_mul,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [binomialLong (Nat.le_of_lt_succ (mem_range.mp hk)),mul_sum]
  exact sum_congr rfl fun j _ => by ac_rfl

theorem packedDot {w q n i : ℕ} (m : ℕ → ℕ → ℕ) (hi : i < n)
    (h : ∀ i < n, _root_.Uniform2754.SideEval.Wide.Thinning.fits w q (m i)) (cap : q.factorial < 2^w) (f : ℕ → ℚ) :
    ∑ k ∈ range (q+1), (m i k : ℚ) * binomial k f =
      ∑ j ∈ range (q+1),
        (digit w (q+j) (digit ((2*q+1)*w) i (_root_.Uniform2754.SideEval.Wide.Thinning.rows w q n m * kernel w q)) : ℚ) /
          ((q.factorial : ℚ) * j.factorial) * f j := by
  rw [thinDot]
  apply sum_congr rfl
  intro j _
  have pos : 0 < (q.factorial : ℚ) * j.factorial :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  rw [readRows m hi h cap,Nat.cast_mul,Nat.cast_mul,mul_div_cancel_left₀ _ pos.ne']

#print axioms packedDot
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
