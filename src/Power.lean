import PoolCharge
namespace Short2755.Primary.Shared
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000
def clip (x : ℚ) := min x (2*d .equal)
def price (x : ℚ) := x - clip x + (clip x)^2/(4*d .equal)

-- Rational tangent inequality, including the zero power case.
theorem tangent (k : ℕ) (x : ℚ) (hx : 0 ≤ x) :
    ((k:ℚ)+1)*x^k ≤ 1+k*x^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    have hs := mul_nonneg (show 0 ≤ ((k:ℚ)+1)*x^k by positivity) (sq_nonneg (x-1))
    rw [pow_succ x (k+1), pow_succ]
    rw [pow_succ] at ih
    linarith only [hs,ih]

theorem optimal {x y : ℚ} (hy : y ≤ x) :
    price x ≤ x-y+y^2/(4*d .equal) := by
  have hd := (repricing .equal).1
  unfold price clip
  rcases le_total x (2*d .equal) with h|h
  · rw [min_eq_left h]
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy)
      (show 0 ≤ 4*d .equal-x-y by linarith)]
  · rw [min_eq_right h]
    field_simp
    nlinarith only [sq_nonneg (y-2*d .equal)]

theorem monotone {x y : ℚ} (hx : 0 ≤ x) (h : x ≤ y) : price x ≤ price y := by
  have hd := (repricing .equal).1
  rcases le_total x (clip y) with h1|h1
  · apply (optimal (le_refl x)).trans
    unfold price
    have hp := div_le_div_of_nonneg_right (pow_le_pow_left₀ hx h1 2) (show 0 ≤ 4*d .equal by positivity)
    linarith only [hp,show clip y ≤ y from min_le_left _ _]
  · exact (optimal h1).trans (by unfold price; linarith only [h])

-- If x ≤ (k+1)d t^k the fractional-moment bill is at most k d t^(k+1).
theorem power (k : ℕ) {x t : ℚ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (h : x ≤ ((k:ℚ)+2)*d .equal*t^(k+1)) :
    price x ≤ ((k:ℚ)+1)*d .equal*t^(k+2) := by
  have hd := (repricing .equal).1
  apply (monotone hx h).trans
  unfold price clip
  rcases le_total (((k:ℚ)+2)*d .equal*t^(k+1)) (2*d .equal) with hc|hc
  · rw [min_eq_left hc,sub_self,zero_add]
    have bound : ((k:ℚ)+2)*t^(k+1) ≤ 2 := by
      apply le_of_mul_le_mul_right _ hd
      linarith only [hc]
    have aux := mul_le_mul_of_nonneg_left (tangent k t ht) (show 0 ≤ (k:ℚ)+2 by positivity)
    have hb : ((k:ℚ)+2)^2*t^k ≤ 4*((k:ℚ)+1) := by
      apply le_of_mul_le_mul_left _ (show 0 < (k:ℚ)+1 by positivity)
      have ha := mul_le_mul_of_nonneg_left aux (show 0 ≤ (k:ℚ)+2 by positivity)
      have hh := mul_le_mul_of_nonneg_left bound (show 0 ≤ (k:ℚ)*((k:ℚ)+2) by positivity)
      linarith only [ha,hh,sq_nonneg (k:ℚ)]
    rw [div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ (d .equal)^2*t^(k+2) by positivity)
    rw [pow_succ t (k+1),pow_succ t k] at hh ⊢
    linarith only [hh]
  · rw [min_eq_right hc]
    have aux := tangent (k+1) t ht
    push_cast at aux
    field_simp
    change ((k:ℚ)+1+1)*t^(k+1) ≤ 1+((k:ℚ)+1)*t^(k+2) at aux
    linarith only [aux]
#print axioms power
end Short2755.Primary.Shared
