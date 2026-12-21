import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! UNTESTED. Summary level of the first-payment records.  If every public stage price `price b i` is bounded by the
record charge `x b i` for nonnegative weights `w i` and step multipliers `s b`, then the weighted public total is
bounded by the weighted record total, which the exact record check compares with reference plus allowance.  No `sorry`. -/
namespace Uniform2754.LightRecordTotal

theorem total_le (price x : ℕ → ℕ → ℚ) (w : ℕ → ℚ) (s : ℕ → ℚ)
    (hw : ∀ i < 3, 0 ≤ w i) (hs : ∀ b < 8, 0 ≤ s b)
    (h : ∀ b < 8, ∀ i < 3, price b i ≤ x b i) :
    ∑ b ∈ Finset.range 8, ∑ i ∈ Finset.range 3, w i * s b * price b i ≤
      ∑ b ∈ Finset.range 8, ∑ i ∈ Finset.range 3, w i * s b * x b i :=
  Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (h b (Finset.mem_range.1 hb) i (Finset.mem_range.1 hi))
      (mul_nonneg (hw i (Finset.mem_range.1 hi)) (hs b (Finset.mem_range.1 hb)))

theorem step_nonneg (b : ℕ) : 0 ≤ (if b < 7 then (4000 : ℚ) / 3999 * (1000 / 999) ^ (6 - b) else 1) := by
  have a : (0 : ℚ) ≤ 4000 / 3999 := by norm_num
  have b' : (0 : ℚ) ≤ 1000 / 999 := by norm_num
  split_ifs
  · exact mul_nonneg a (pow_nonneg b' _)
  · exact zero_le_one

#print axioms total_le
#print axioms step_nonneg
end Uniform2754.LightRecordTotal
