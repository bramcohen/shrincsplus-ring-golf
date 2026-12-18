import MomentPrice
namespace Short2755.Primary.RootGame.Alias29
open Finset Moment
noncomputable section
set_option maxHeartbeats 5000000

theorem tangent {p y : ℚ} (t : ℚ) (hp : 0 ≤ p) (hz : p = 0 → y = 0) :
    2*t*y ≤ y^2/p + p*t^2 := by
  rcases hp.eq_or_lt with h|h
  · rw [hz h.symm, ←h]
    simp
  · rw [←sub_le_iff_le_add, le_div_iff₀ h]
    nlinarith [sq_nonneg (y - p*t)]

variable {J : Type} [Fintype J]

/-- Each positive retained amount must have a positive allocation. No independence assumption. -/
theorem allocation (p y : J → ℚ) (hp : ∀ j, 0 ≤ p j)
    (hz : ∀ j, p j = 0 → y j = 0) (mass : ∑ j, p j ≤ 1) :
    (∑ j, y j)^2 ≤ ∑ j, (y j)^2 / p j := by
  let t := ∑ j, y j
  have h : ∑ j, 2*t*y j ≤ ∑ j, ((y j)^2 / p j + p j*t^2) :=
    sum_le_sum fun j _ => tangent t (hp j) (hz j)
  rw [←mul_sum, sum_add_distrib, ←sum_mul] at h
  change t^2 ≤ _
  change 2*t*t ≤ _ at h
  linarith only [h, mul_le_mul_of_nonneg_right mass (sq_nonneg t)]

/-- Price all direct histories together and pay repair mass at unit rate. -/
theorem paths {b : ℚ} (hb : 0 < b) (x y p : J → ℚ) (z : ℚ)
    (hp : ∀ j, 0 ≤ p j) (hz : ∀ j, p j = 0 → y j = 0)
    (mass : ∑ j, p j ≤ 1) (amount : ∑ j, y j ≤ z) :
    fee b z ≤ z - (∑ j, x j) + ∑ j, (x j - y j + (y j)^2 / p j / (4*b)) := by
  apply (optimalAt hb amount).trans
  rw [sum_add_distrib, sum_sub_distrib, ←sum_div]
  linarith only [div_le_div_of_nonneg_right (allocation p y hp hz mass)
    (show 0 ≤ 4*b by positivity)]
#print axioms paths
end
end Short2755.Primary.RootGame.Alias29
