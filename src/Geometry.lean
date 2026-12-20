import Local
import Mathlib.Tactic.Linarith
namespace LocalComparison
-- y and p are visited at depths one and two, n is the unreduced
-- last step. Relative coordinates put the target owner at zero.
theorem classify (y p n i j : ℕ) (hy : y < 2049) (hi : i < 2) (hj : j < 2)
    (hp : p = (2*y+i)%2049) (hn : n = 2*p+j) :
    n < 4098 ∧
    (y < 2 → n < 8 ∧ y = n/4) ∧
    (p < 4 → n < 8 ∧ p = n/2) ∧
    (n%2049 < 8 ↔ n < 8 ∨ (2049 ≤ n ∧ n < 2057)) := by
  have h₁ : y < 2 → p = 2*y+i := fun h => hp.trans (Nat.mod_eq_of_lt (by omega))
  have h₂ : n%2049 = n ∨ n%2049 = n-2049 := by
    by_cases e : n < 2049
    · exact .inl (Nat.mod_eq_of_lt e)
    · exact .inr ((Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega)))
  omega

-- Under a point cap of 1/2048 on the penultimate position and
-- a fresh final bit, even the expensive strip can be charged in full.
open Finset
theorem capped (a : ℚ) (c b u v : ℕ → ℚ)
    (hc : ∀ j < 8, a ≤ c j) (hb : ∀ j < 8, a ≤ b j)
    (hu : ∀ j < 8, u j ≤ 1/4096) (hv : ∀ j < 8, v j ≤ 1/4096) :
    a + (∑ j ∈ range 8, (u j * (c j-a) + v j * (b j-a))) + 6*gain a b/4096 ≤ ref a c b := by
  have h : (∑ j ∈ range 8, (u j * (c j-a) + v j * (b j-a))) ≤
      (1/4096:ℚ)*gain a c + (1/4096:ℚ)*gain a b := by
    unfold gain
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    exact add_le_add (mul_le_mul_of_nonneg_right (hu j hj') (sub_nonneg.mpr (hc j hj')))
      (mul_le_mul_of_nonneg_right (hv j hj') (sub_nonneg.mpr (hb j hj')))
  unfold ref
  rw [stripEq 512 (by decide),stripEq 512 (by decide)]
  norm_num
  linarith

#print axioms classify
#print axioms capped
end LocalComparison
