import Uniform2752InteriorBandUpperRoot

/-! Rational interpretations of the final upward roundings in
the price routine. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
open Uniform2752InteriorBandValue
set_option autoImplicit false

theorem round_up (n d : ℕ) (pos : 0 < d) : (n : ℚ) / d ≤ cdiv n d := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast ceil_mul n d pos

theorem charge_round (h W D L : ℕ) (w : 0 < W) (p : 0 < D) (l : 0 < L) :
    (h : ℚ) / (W * (D : ℚ)^4) ≤ (cdiv (h*L) (W*D^4) : ℚ) / L := by
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div]
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast ceil_mul (h*L) (W*D^4) (by positivity)

theorem donor_round (y h W D E : ℕ)
    (hn : 0 < h) (w : 0 < W) (p : 0 < D) (e : 0 < E) :
    (y : ℚ) / D ≤ (h : ℚ) / (W * (D : ℚ)^4) *
      ((cdiv (y*E*W*D^3) h : ℚ) / E) := by
  have upper := round_up (y*E*W*D^3) h hn
  push_cast at upper
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right upper (by positivity)) (by positivity))
  field_simp

theorem marker_round (t f L E : ℕ) (l : 0 < L) (e : 0 < E) :
    (t : ℚ) * f / (E * (L : ℚ)) ≤ (cdiv (t*f) L : ℚ) / E := by
  have h := round_up (t*f) L l
  rw [Nat.cast_mul] at h
  rw [mul_comm (E : ℚ),← div_div]
  exact div_le_div_of_nonneg_right h (by positivity)

#print axioms charge_round
#print axioms donor_round
#print axioms marker_round
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
