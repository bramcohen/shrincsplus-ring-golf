import Uniform2754ChainWarmProofTraceLight
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Intervals

/-!
UNTESTED draft (not built by the author).

`foldAge` as the evaluation, at the radix `R`, of an explicit polynomial in `N[X]`, and
coefficientwise monotonicity of that polynomial in the occupancy `W`.

* `accumulate_eq_sum`: `accumulate f n = sum_{j<n} f j`.
* `foldPoly`: the polynomial with the same terms as `foldAge`.
* `foldAge_eq_eval`: `foldAge W q a b R k i g F G = (foldPoly ...).eval R`.
* `foldPoly_coeff_mono`: `W <= W'` entrywise gives every coefficient `<=`.
With `ShadowDigits.part_evalL` (no slot carries) this makes the packed `foldAge` digits
monotone in `W`.
-/

namespace WarmCore.Intake.Light

open WarmCore.Token WarmCore.Intake Polynomial

theorem accumulate_eq_sum (f : Nat → Nat) (n : Nat) :
    accumulate f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => simp [accumulate, ih, Finset.sum_range_succ]

#print axioms accumulate_eq_sum

noncomputable def foldPoly (W : Occupancy) (q a b k i g F G : Nat) : Polynomial Nat :=
  ∑ c ∈ Finset.range (q - (k + i + g) + 1), ∑ C ∈ Finset.range (min c 1 + 1),
    Polynomial.C (W k i g c F G C * a ^ c) *
      ((1 + 4 * X) ^ C * ((1 + 2 * X) ^ (c - C) *
        (Polynomial.C a + Polynomial.C b * X) ^ (q - (k + i + g + c))))

theorem foldAge_eq_eval (W : Occupancy) (q a b R k i g F G : Nat) :
    foldAge W q a b R k i g F G = (foldPoly W q a b k i g F G).eval R := by
  unfold foldAge foldPoly
  rw [accumulate_eq_sum, eval_finset_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [accumulate_eq_sum, eval_finset_sum]
  apply Finset.sum_congr rfl
  intro C _
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X, eval_ofNat]
  ring

#print axioms foldAge_eq_eval

theorem foldPoly_coeff_mono (W W' : Occupancy)
    (hW : ∀ k i g c F G C, W k i g c F G C ≤ W' k i g c F G C)
    (q a b k i g F G m : Nat) :
    (foldPoly W q a b k i g F G).coeff m ≤ (foldPoly W' q a b k i g F G).coeff m := by
  unfold foldPoly
  rw [finset_sum_coeff, finset_sum_coeff]
  apply Finset.sum_le_sum
  intro c _
  rw [finset_sum_coeff, finset_sum_coeff]
  apply Finset.sum_le_sum
  intro C _
  rw [coeff_C_mul, coeff_C_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (hW _ _ _ _ _ _ _) (Nat.le_refl _)) (Nat.le_refl _)

#print axioms foldPoly_coeff_mono

end WarmCore.Intake.Light
