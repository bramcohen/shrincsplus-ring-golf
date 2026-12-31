import Uniform2752FinalPDiagLemmas
namespace Short2755.Primary.RootGame.Alias29.Draw2754P.FeeShare
open Finset
theorem fee_scale {c b x : ℚ} (hc : 0 < c) :
  Moment.fee (c*b) (c*x) = c * Moment.fee b x := by
 unfold Moment.fee Moment.cut
 by_cases h : x ≤ 2*b
 · have h' : c*x ≤ 2*(c*b) := by
    have := mul_le_mul_of_nonneg_left h hc.le
    linarith
   rw [min_eq_left h, min_eq_left h']
   by_cases hb : b = 0
   · simp [hb]
   · field_simp
 · have h1 : 2*b ≤ x := (not_le.mp h).le
   have h' : 2*(c*b) ≤ c*x := by
    have := mul_le_mul_of_nonneg_left h1 hc.le
    linarith
   rw [min_eq_right h1, min_eq_right h']
   by_cases hb : b = 0
   · simp [hb]
   · field_simp
theorem fee_at_zero {b : ℚ} (hb : 0 ≤ b) : Moment.fee b 0 = 0 := by
 unfold Moment.fee Moment.cut
 rw [min_eq_left (by linarith : (0:ℚ) ≤ 2*b)]
 simp
theorem fee_share {J : Type} [Fintype J] {θ : ℚ} (hθ : 0 ≤ θ) (q X : J → ℚ)
  (hq : ∀ j, 0 ≤ q j) (hX : ∀ j, 0 ≤ X j) (hs : ∑ j, q j ≤ 1) :
  Moment.fee θ (∑ j, X j) ≤ ∑ j, Moment.fee (q j * θ) (X j) := by
 rcases hθ.eq_or_lt with h | h
 · subst h
   rw [DiagLemmas.fee_zero (sum_nonneg fun j _ => hX j)]
   apply le_of_eq
   apply sum_congr rfl
   intro j _
   rw [mul_zero, DiagLemmas.fee_zero (hX j)]
 · have hs' : ∑ j, q j * θ ≤ θ := by
    rw [← sum_mul]
    have := mul_le_mul_of_nonneg_right hs hθ
    linarith
   exact DiagLemmas.fee_split h (fun j => q j * θ) X (fun j => mul_nonneg (hq j) hθ) hX hs'
theorem fee_share_scaled {J : Type} [Fintype J] {θ : ℚ} (hθ : 0 ≤ θ) (q X : J → ℚ)
  (hq : ∀ j, 0 ≤ q j) (hX : ∀ j, 0 ≤ X j) (hs : ∑ j, q j ≤ 1)
  (hz : ∀ j, q j = 0 → X j = 0) :
  Moment.fee θ (∑ j, X j) ≤ ∑ j, q j * Moment.fee θ (X j / q j) := by
 refine (fee_share hθ q X hq hX hs).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
 by_cases h : q j = 0
 · rw [h, hz j h]
   simp [Moment.fee, Moment.cut]
 · have hpos : 0 < q j := lt_of_le_of_ne (hq j) (Ne.symm h)
   have e : q j * (X j / q j) = X j := by field_simp
   have := fee_scale (c := q j) (b := θ) (x := X j / q j) hpos
   rw [e] at this
   exact this
#print axioms fee_scale
#print axioms fee_at_zero
#print axioms fee_share
#print axioms fee_share_scaled
end Short2755.Primary.RootGame.Alias29.Draw2754P.FeeShare
