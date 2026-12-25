import Uniform2754FinalPMeanOK
import Uniform2752FinalPMeanOK4
set_option autoImplicit false
/-! Finite sum step for the clipped lifted mean: the insertion lemma on the ordered pair sum
`R = (sum V)^2 - sum V^2`, the split `X/G = min c (X/G) + max 0 (X - c G)/G`, and the
combined inequality `max c ((sum X)/G) <= c + (sum h)/G + R/(2c)`. -/
namespace Short2755.Primary.RootGame.Alias29.Draw2752P
open Short2755.Primary.RootGame.Alias29.Draw2754P
open Finset

theorem insert_bound {J : Type} [DecidableEq J] (c : ℚ)
    (d v : J → ℚ) (hd : ∀ j, 0 ≤ d j) (hc : ∀ j, d j ≤ c)
    (hv : ∀ j, d j ≤ v j) (A : Finset J) :
    0 ≤ (∑ j ∈ A, v j)^2 - ∑ j ∈ A, (v j)^2 ∧
    2*c*((∑ j ∈ A, d j)-c) ≤ (∑ j ∈ A, v j)^2 - ∑ j ∈ A, (v j)^2 := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    constructor
    · norm_num
    · nlinarith only [sq_nonneg c]
  | @insert j A hj ih =>
    rw [sum_insert hj, sum_insert hj, sum_insert hj]
    have hS : 0 ≤ ∑ k ∈ A, d k := sum_nonneg fun k _ => hd k
    have hZ : (∑ k ∈ A, d k) ≤ ∑ k ∈ A, v k :=
      sum_le_sum fun k _ => hv k
    have hV := mul_nonneg ((hd j).trans (hv j)) (hS.trans hZ)
    have inc := mul_le_mul (hv j) hZ hS ((hd j).trans (hv j))
    constructor
    · nlinarith only [ih.1,hV]
    rcases le_total (∑ k ∈ A, d k) c with lo|hi
    · nlinarith only [ih.1,inc,
        mul_nonneg (sub_nonneg.mpr (hc j)) (sub_nonneg.mpr lo)]
    · nlinarith only [ih.2,inc,mul_nonneg (hd j) (sub_nonneg.mpr hi)]

theorem split_dh (c G X : ℚ) (hc : 0 < c) (hG : 0 < G) (hX : 0 ≤ X) :
    X/G = min c (X/G) + max 0 (X - c*G)/G := by
  rcases le_total X (c*G) with h | h
  · have h' : X/G ≤ c := by rwa [div_le_iff₀ hG]
    rw [min_eq_right h', max_eq_left (by linarith)]
    simp
  · have h' : c ≤ X/G := by rwa [le_div_iff₀ hG]
    have hcG : c*G/G = c := mul_div_cancel_right₀ c hG.ne'
    rw [min_eq_left h', max_eq_right (by linarith), sub_div, hcG]
    ring

theorem step_one {J : Type} [Fintype J] [DecidableEq J] (c G : ℚ) (hc : 0 < c) (hG : 0 < G)
    (X V : J → ℚ) (hX : ∀ j, 0 ≤ X j) (hV : ∀ j, min c (X j/G) ≤ V j) :
    max c ((∑ j, X j)/G) ≤ c + (∑ j, max 0 (X j - c*G))/G +
      ((∑ j, V j)^2 - ∑ j, (V j)^2)/(2*c) := by
  have hsum : (∑ j, X j)/G =
      (∑ j, min c (X j/G)) + (∑ j, max 0 (X j - c*G))/G := by
    rw [sum_div, sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => split_dh c G (X j) hc hG (hX j)
  obtain ⟨hR0, hR2⟩ := insert_bound c (fun j => min c (X j/G)) V
    (fun j => le_min hc.le (div_nonneg (hX j) hG.le)) (fun j => min_le_left _ _) hV univ
  have hh : 0 ≤ (∑ j, max 0 (X j - c*G))/G :=
    div_nonneg (sum_nonneg fun j _ => le_max_left _ _) hG.le
  have hR : 0 ≤ ((∑ j, V j)^2 - ∑ j, (V j)^2)/(2*c) :=
    div_nonneg hR0 (by linarith)
  rw [hsum]
  refine max_le (by linarith) ?_
  by_cases hcase : c ≤ ∑ j, min c (X j/G)
  · have : (∑ j, min c (X j/G)) - c ≤ ((∑ j, V j)^2 - ∑ j, (V j)^2)/(2*c) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [hR2]
    linarith
  · push_neg at hcase
    linarith

end Short2755.Primary.RootGame.Alias29.Draw2752P