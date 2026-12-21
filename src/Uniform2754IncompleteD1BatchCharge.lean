import Uniform2754IncompleteD1BatchStrict
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

def outputMass (q n shift x i j : ℕ) :=
  mass q (field 704 q (estimate q n shift x) i) j

theorem batchCharge {α : Type} (s : Finset α) (m : α → ℕ → ℕ) (w : α → ℕ → ℕ)
    {q n shift x i : ℕ} (hq : q ≤ 28) (hd : shift ≤ 176)
    (ok : checkEstimate q n shift x = true) (hi : i < n)
    (cover : ∀ k ≤ q, 0 < k → ∑ a ∈ s, m a k * w a k ≤ field 704 q x i k)
    (f : ℕ → ℚ) (nn : ∀ j, 0 ≤ f j) :
    (∑ a ∈ s, ∑ j ∈ range (q+1),
      (strictThin q (fun k => mass q (m a) k * w a k) j : ℚ) * (1 / 2^shift * f j)) ≤
      ∑ j ∈ range (q+1), (outputMass q n shift x i j : ℚ) * f j := by
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  have h := batchScaled s m w hq hd ok hi (Nat.le_of_lt_succ (mem_range.mp hj)) cover
  have le : (↑(∑ a ∈ s, strictThin q (fun k => mass q (m a) k * w a k) j) : ℚ) ≤
      (outputMass q n shift x i j : ℚ) * 2^shift := by
    rw [mul_comm]
    unfold outputMass
    exact_mod_cast h
  rw [←sum_mul,←Nat.cast_sum,←mul_assoc,←mul_div_assoc,mul_one]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr le) (nn j)

#print axioms batchCharge
end Uniform2754.SideEval.Wide.Thinning
