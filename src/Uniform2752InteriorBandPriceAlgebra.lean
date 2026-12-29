import Uniform2752InteriorBandMarkerProd

/-! Transfer the packed maximum comparison to the denominator
of the rounded cost and one price factor per marker. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
set_option autoImplicit false

theorem clear_price (s m w d b a p f h k : ℕ)
    (pm : 0 < m) (pw : 0 < w) (pd : 0 < d) (pa : 0 < a) (pp : 0 < p)
    (bound : b * (a*p)^k ≤ f^k * (h*m^k)) :
    (s : ℚ) / (m^k * (w * (d : ℚ)^4)) * b ≤
      (h : ℚ) / (w * (d : ℚ)^4) * (s * ((f : ℚ) / (a * (p : ℚ)))^k) := by
  have e : (b : ℚ) * (a * (p : ℚ))^k ≤ (f : ℚ)^k * (h * (m : ℚ)^k) := by
    exact_mod_cast bound
  rw [div_pow,← mul_div_assoc,mul_comm (_ / _ : ℚ) (b : ℚ),← mul_div_assoc,div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  convert mul_le_mul_of_nonneg_left e (show (0 : ℚ) ≤ s * (w * (d : ℚ)^4) by positivity) using 1 <;> ring

#print axioms clear_price
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
