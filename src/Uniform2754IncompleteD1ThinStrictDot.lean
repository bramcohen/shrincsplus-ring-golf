import Uniform2754IncompleteD1ThinDot

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide.Thinning
open _root_.Uniform2754.SideEval.Wide (digit)

def partialBinomial (k : ℕ) (f : ℕ → ℚ) :=
  ∑ j ∈ range k, (k.choose j : ℚ) * f j

theorem diagonal (k : ℕ) (f : ℕ → ℚ) :
    binomial k f = partialBinomial k f + f k := by
  rw [binomial,partialBinomial,sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul]

theorem strictDot (q : ℕ) (m : ℕ → ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ range (q+1), (m k : ℚ) * partialBinomial k f =
      ∑ j ∈ range (q+1), (strictThin q m j : ℚ) * f j := by
  have e := thinDot q m f
  have t : ∑ j ∈ range (q+1), (thin q m j : ℚ) * f j =
      ∑ j ∈ range (q+1), ((strictThin q m j : ℚ) + m j) * f j := by
    refine sum_congr rfl fun j hj => ?_
    rw [thinSplit q m (Nat.le_of_lt_succ (mem_range.mp hj)),Nat.cast_add]
  rw [t] at e
  simp only [diagonal,mul_add,add_mul,sum_add_distrib] at e
  exact add_right_cancel e

theorem strictPackedDot {w q n i : ℕ} (m : ℕ → ℕ → ℕ) (hi : i < n)
    (h : ∀ i < n, _root_.Uniform2754.SideEval.Wide.Thinning.fits w q (m i)) (cap : q.factorial < 2^w) (f : ℕ → ℚ) :
    ∑ k ∈ range (q+1), (m i k : ℚ) * partialBinomial k f =
      ∑ j ∈ range (q+1),
        (digit w (q+j) (digit ((2*q+1)*w) i (_root_.Uniform2754.SideEval.Wide.Thinning.rows w q n m * strictKernel w q)) : ℚ) /
          ((q.factorial : ℚ) * j.factorial) * f j := by
  rw [strictDot]
  apply sum_congr rfl
  intro j _
  have pos : 0 < (q.factorial : ℚ) * j.factorial :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  rw [readStrict m hi h cap,Nat.cast_mul,Nat.cast_mul,mul_div_cancel_left₀ _ pos.ne']

#print axioms strictPackedDot
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
