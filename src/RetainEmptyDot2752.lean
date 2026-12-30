import RetainTariff2752
import RetainProductsProof2752

namespace RetainPacked2752.Products
open Finset
set_option autoImplicit false

def emptyDot (q unit : ℕ) (B : Tickets) (T : Prices) :=
  unit * add (fun i => B 15 0 i * T 0 i) (q+1)

theorem emptyDot_eq (q unit : ℕ) (B : Tickets) (P T : Prices)
    (hp : ∀ v, v < 16 → P v 0 = if v=15 then unit else 0) :
    tariffNum q 0 0 0 16 B P T 0 = emptyDot q unit B T := by
  have h (w : ℕ → ℕ) : bin 0 w 0 = w 0 := by
    rw [bin_eq _ _ _ le_rfl]
    simp
  have hf (v i : ℕ) (hi : i < q+1) : front q 0 B v i = B v 0 i := by
    simp [front, add, descend, liftPoly, front.padTicket, Nat.le_of_lt_succ hi]
  have hg (v i : ℕ) : rear 0 P T v i = P v 0 * T 0 i := by
    simp [rear, add, asleep, triangle, sample]
  rw [tariffNum, dots, h]
  simp only [Nat.sub_zero, pow_zero, one_mul, h, column, Nat.add_zero, add_eq]
  rw [sum_eq_single_of_mem 15 (by decide)]
  · rw [corr_eq _ _ _ _ _ le_rfl, emptyDot, add_eq, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [hf _ _ (mem_range.mp hi), hg, hp _ (by decide), if_pos rfl, zero_add, mul_left_comm]
  · intro v hv hne
    rw [corr_eq _ _ _ _ _ le_rfl]
    apply sum_eq_zero
    intro i _
    rw [hg, hp _ (mem_range.mp hv), if_neg hne, zero_mul, mul_zero]

end RetainPacked2752.Products
