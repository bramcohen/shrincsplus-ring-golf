import MomentPrice
namespace Short2755.Primary.RootGame.Moment
set_option autoImplicit false
noncomputable section
theorem fee_at_zero (x : ℚ) (hx : 0 ≤ x) : fee 0 x = x := by
 unfold fee cut
 simp [min_eq_right hx]
theorem fee_mono {b x y : ℚ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hxy : x ≤ y) : fee b x ≤ fee b y := by
 rcases hb.eq_or_lt with h0 | hpos
 · subst h0
   rw [fee_at_zero x hx, fee_at_zero y (hx.trans hxy)]
   exact hxy
 · have h4 : 0 < 4 * b := by positivity
   rcases le_total x (2 * b) with h1 | h1
   · rcases le_total y (2 * b) with h2 | h2
     · unfold fee cut
       rw [min_eq_left h1, min_eq_left h2]
       have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
       have := div_le_div_of_nonneg_right hsq h4.le
       linarith
     · unfold fee cut
       rw [min_eq_left h1, min_eq_right h2]
       have e : (2 * b) ^ 2 / (4 * b) = b := by field_simp; ring
       have hxb : x ^ 2 / (4 * b) ≤ b := by
        rw [div_le_iff₀ h4]
        nlinarith
       rw [e]
       linarith
   · rcases le_total y (2 * b) with h2 | h2
     · have hxy' : x = y := le_antisymm hxy (by linarith)
       rw [hxy']
     · unfold fee cut
       rw [min_eq_right h1, min_eq_right h2]
       linarith
#print axioms fee_mono
end
end Short2755.Primary.RootGame.Moment
