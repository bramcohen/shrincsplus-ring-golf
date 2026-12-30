import Uniform2752LargeSweepTails
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type}

/-- Selection by a common multiplier and individual upward rounding.
Here r is the ratio bound for sets with the cardinality of J and m is
the unselected moment. All powers are taken before rounding. -/
theorem selection (J : Finset X) (v a : X → ℚ) (cost N r h m D : ℚ)
    (hv : ∀ x ∈ J, 0 ≤ v x) (ha : ∀ x ∈ J, h * v x ≤ m * a x)
    (hn : 0 ≤ N) (hh : 0 ≤ h) (hm : 0 < m) (hd : 0 < D)
    (ratio : cost ≤ r * ∏ x ∈ J, v x)
    (scale : r * (D * m)^J.card ≤ N * h^J.card) :
    cost ≤ N * ∏ x ∈ J, (a x / D) := by
  have mul : h^J.card * ∏ x ∈ J, v x ≤ m^J.card * ∏ x ∈ J, a x := by
    simpa only [prod_mul_distrib,prod_const] using
      prod_le_prod (s := J) (f := fun x => h * v x) (g := fun x => m * a x)
        (fun x hx => mul_nonneg hh (hv x hx)) ha
  rw [prod_div_distrib,prod_const,← mul_div_assoc,le_div_iff₀ (pow_pos hd _)]
  apply le_of_mul_le_mul_right _ (pow_pos hm J.card)
  calc
    _ ≤ (r * ∏ x ∈ J, v x) * D^J.card * m^J.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ratio
        (pow_pos hd _).le) (pow_pos hm _).le
    _ = r * (D * m)^J.card * ∏ x ∈ J, v x := by rw [mul_pow]; ring
    _ ≤ N * h^J.card * ∏ x ∈ J, v x :=
      mul_le_mul_of_nonneg_right scale (prod_nonneg hv)
    _ = N * (h^J.card * ∏ x ∈ J, v x) := mul_assoc _ _ _
    _ ≤ N * (m^J.card * ∏ x ∈ J, a x) := mul_le_mul_of_nonneg_left mul hn
    _ = _ := by ring

#print axioms selection
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
