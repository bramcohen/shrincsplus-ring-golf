import Mathlib

/-! FinalDate2752 (1). Account for each lost terminal state on at most
two joint profiles. No independence of center count and profile. -/
namespace Uniform2752.Heavy.Final
open Finset
set_option autoImplicit false
noncomputable section

variable {I P : Type} [Fintype I] [Fintype P]

def census (compatible : I → P → ℚ) (w : I → ℚ) (p : P) :=
  ∑ i, w i * compatible i p

theorem census_mono (A : I → P → ℚ) (a : ∀ i p, 0 ≤ A i p)
    (v w : I → ℚ) (vw : ∀ i, v i ≤ w i) (p : P) :
    census A v p ≤ census A w p :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (vw i) (a i p)

theorem census_loss (A : I → P → ℚ) (width : ∀ i, (∑ p, A i p) ≤ 2)
    (v w : I → ℚ) (vw : ∀ i, v i ≤ w i) (E : ℚ)
    (loss : (∑ i, (w i - v i)) ≤ E) :
    (∑ p, (census A w p - census A v p)) ≤ 2*E := by
  unfold census
  simp only [← sum_sub_distrib,← sub_mul]
  rw [sum_comm]
  calc
    _ ≤ ∑ i, (w i - v i)*2 := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (width i) (sub_nonneg.mpr (vw i))
    _ ≤ _ := by rw [← sum_mul,mul_comm]; exact mul_le_mul_of_nonneg_left loss (by norm_num)

theorem price_loss (N Y M K : P → ℚ) (E top : ℚ)
    (full : ∀ p, 2^256 * M p ≤ N p) (sub : ∀ p, Y p ≤ N p)
    (loss : (∑ p, (N p - Y p)) ≤ 2*E)
    (lo : ∀ p, 0 ≤ K p) (hi : ∀ p, K p ≤ top) (pos : 0 ≤ top) :
    2^256 * (∑ p, M p * K p) ≤ (∑ p, Y p * K p) + 2*E*top := by
  rw [mul_sum]
  calc
    _ ≤ ∑ p, (Y p * K p + (N p - Y p)*top) := by
      refine sum_le_sum fun p _ => ?_
      rw [← mul_assoc]
      calc
        _ ≤ N p * K p := mul_le_mul_of_nonneg_right (full p) (lo p)
        _ = Y p * K p + (N p - Y p)*K p := by ring
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (hi p)
          (sub_nonneg.mpr (sub p))) _
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right loss pos) _

theorem charge (A : I → P → ℚ) (a : ∀ i p, 0 ≤ A i p)
    (width : ∀ i, (∑ p, A i p) ≤ 2)
    (v w : I → ℚ) (vw : ∀ i, v i ≤ w i) (E : ℚ)
    (loss : (∑ i, (w i - v i)) ≤ E)
    (M K : P → ℚ) (top : ℚ) (full : ∀ p, 2^256 * M p ≤ census A w p)
    (lo : ∀ p, 0 ≤ K p) (hi : ∀ p, K p ≤ top) (pos : 0 ≤ top) :
    2^256 * (∑ p, M p * K p) ≤ (∑ p, census A v p * K p) + 2*E*top :=
  price_loss _ _ _ _ _ _ full (census_mono A a v w vw)
    (census_loss A width v w vw E loss) lo hi pos

#print axioms census_mono
#print axioms census_loss
#print axioms price_loss
#print axioms charge
end
end Uniform2752.Heavy.Final
