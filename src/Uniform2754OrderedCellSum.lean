import Uniform2754OrderedAssignFee
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
/-!
UNTESTED (not built by the author).

Piece (15): the first term of the per-cell ordered price, as a sum.  The EndReview text: "Sum over all
placements, shapes and suffix cells.  Only injective placements appear", with the assignment contribution
`P_f (B)_i (C)_j (D)_h (n)_(D-h) / 2048^(D-h)` for `i, j, h` marks assigned into `B, C, D` slots, `f = A + B +
C - i - j` and `n = q + 1 - k - m - f`.

`cellContribution Tval Pf q k m A B C D` is the contribution of ONE suffix cell `T[k,A,B,C,D] = Tval`:
the sum over `i <= B`, `j <= C`, `h <= D` of `Tval * assignFee (Pf f) B C D i j h n`.  `Pf : N -> Q` is the prefix
price as a function of the number `f` of assignments (a parameter, from the generator).

Lemmas: nonnegativity, monotone in `Pf` and in `Tval`, zero when `Tval = 0`.  The full ordered price is a
further sum of these over shapes and suffix cells (next piece); the per-cell bound of
`OrderedSoundSkeleton.orderedSound_of_bound` is then a comparison with that sum.

Consumer: the `price` argument of `OrderedSoundSkeleton.orderedO` (through the sum over shapes and cells).
Nothing else uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign
open Finset

/-- One suffix cell contribution: the sum over `i <= B`, `j <= C`, `h <= D` of `Tval * assignFee`. -/
def cellContribution (Tval : ℚ) (Pf : ℕ → ℚ) (q k m A B C D : ℕ) : ℚ :=
  ∑ i ∈ range (B + 1), ∑ j ∈ range (C + 1), ∑ h ∈ range (D + 1),
    Tval * assignFee (Pf (assignCount A B C i j)) B C D i j h (freeSlots q k m (assignCount A B C i j))

theorem cellContribution_nonneg {Tval : ℚ} {Pf : ℕ → ℚ} (hT : 0 ≤ Tval) (hP : ∀ f, 0 ≤ Pf f)
    (q k m A B C D : ℕ) : 0 ≤ cellContribution Tval Pf q k m A B C D := by
  unfold cellContribution
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg hT (assignFee_nonneg (hP _) _ _ _ _ _ _ _)

theorem cellContribution_mono_P {Tval : ℚ} {Pf Pf' : ℕ → ℚ} (hT : 0 ≤ Tval) (h : ∀ f, Pf f ≤ Pf' f)
    (q k m A B C D : ℕ) :
    cellContribution Tval Pf q k m A B C D ≤ cellContribution Tval Pf' q k m A B C D := by
  unfold cellContribution
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (assignFee_mono (h _) _ _ _ _ _ _ _) hT

theorem cellContribution_mono_T {Tval Tval' : ℚ} {Pf : ℕ → ℚ} (hP : ∀ f, 0 ≤ Pf f) (h : Tval ≤ Tval')
    (q k m A B C D : ℕ) :
    cellContribution Tval Pf q k m A B C D ≤ cellContribution Tval' Pf q k m A B C D := by
  unfold cellContribution
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right h (assignFee_nonneg (hP _) _ _ _ _ _ _ _)

theorem cellContribution_zero (Pf : ℕ → ℚ) (q k m A B C D : ℕ) :
    cellContribution 0 Pf q k m A B C D = 0 := by
  unfold cellContribution
  simp

#print axioms cellContribution_nonneg
#print axioms cellContribution_mono_P
#print axioms cellContribution_mono_T
#print axioms cellContribution_zero

end Uniform2754.OrderedAssign
