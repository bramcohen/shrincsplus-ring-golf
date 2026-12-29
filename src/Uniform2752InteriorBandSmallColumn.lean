import Uniform2752InteriorBandSmallCells
import Uniform2752InteriorBandSmallSum

/-! Each of the three ages contributes at most 1024 times the
per-head allowance. The unrestricted expression also works at R=0. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

def factor (i : Fin 3) : ℚ := 2^(7+i.val) - 1

theorem weight_cap (G : Finset ℤ) (x : Marker) : weight G x ≤ 8 := by
  have h := width G x
  have b : (part G x).card ≤ 8 := h.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  unfold weight
  exact_mod_cast b

theorem column (G : Finset ℤ) (edge : Marker → ℚ) (e0 : ∀ x, 0 ≤ edge x)
    (u : ℚ) (u0 : 0 ≤ u) (cap : ∀ i, ∑ j, edge (i,j) ≤ factor i * u) :
    ∑ x, weight G x * edge x ≤ (3 * 1024) * u := by
  have one (i : Fin 3) : ∑ j, weight G (i,j) * edge (i,j) ≤ 1024 * u := by
    let b := (2:ℚ)^(3-i.val)
    have t : b * factor i ≤ 1024 := by fin_cases i <;> norm_num [b,factor]
    have le : ∀ j, weight G (i,j) ≤ b := by
      intro j
      unfold weight b
      exact_mod_cast width G (i,j)
    refine le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le j) (e0 _)) ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (cap i) (by unfold b; positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right t u0
  rw [Fintype.sum_prod_type,mul_assoc]
  simpa using sum_le_sum (s := univ) (fun i _ => one i)

theorem list_bound {k l : ℕ} (G : Finset ℤ) (edge : Fin l → Marker → ℚ)
    (e0 : ∀ i x, 0 ≤ edge i x) (u : Fin l → ℚ) (u0 : ∀ i, 0 ≤ u i)
    (cap : ∀ i a, ∑ j, edge i (a,j) ≤ factor a * u i)
    (F : Finset (Fin k → Marker)) :
    (∑ p ∈ F, ∑ e : Fin l ↪ Fin k, cost (weight G) edge p e) ≤
      (k.descFactorial l : ℚ) * ((3 * G.card : ℚ)^(k-l) * ((3 * 1024)^l * ∏ i, u i)) :=
  small_bound _ _ (weight_nonneg G) e0 F _ _ (weight_sum G)
    (fun i => column G _ (e0 i) _ (u0 i) (cap i))

#print axioms list_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
