import Sibling
namespace Short2755.Primary.Shared
open ShrincsGolfCandidate.CodeW
set_option maxHeartbeats 2000000

-- Conditional on a fixed split, the two last-level guard scores use
-- disjoint sets of helper words and last leaves. Average before clipping.
theorem jointGuard {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (a : A → ℚ) (b : B → ℚ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {r w : ℚ} (hr : 0 ≤ r) (hw : umean A a * umean B b ≤ w^2) :
    umean (A × B) (fun ij => clip (r*a ij.1) * clip (r*b ij.2)) / (4*d .equal)
      ≤ price (r*w) := by
  have hd := (repricing .equal).1
  have nn {z : ℚ} (hz : 0 ≤ z) : 0 ≤ clip z := le_min hz (by positivity)
  rw [div_le_iff₀ (by positivity)]
  rcases le_total (r*w) (2*d .equal) with h|h
  · have bound : umean (A × B) (fun ij => clip (r*a ij.1) * clip (r*b ij.2)) ≤
          umean (A × B) (fun ij => (r*a ij.1)*(r*b ij.2)) := by
      apply umean_mono
      intro ij
      exact mul_le_mul (min_le_left _ _) (min_le_left _ _)
        (nn (mul_nonneg hr (hb _))) (mul_nonneg hr (ha _))
    apply bound.trans
    rw [umean_prod_mul (fun i => r*a i) (fun j => r*b j), umean_mul_left,umean_mul_left]
    unfold price clip
    rw [min_eq_left h,sub_self,zero_add,div_mul_cancel₀ _ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg r)]
  · have z : umean (A × B) (fun _ => (2*d .equal)^2) = (2*d .equal)^2 := by
      unfold umean
      simp [nsmul_eq_mul]
    refine le_trans (b := umean (A × B) (fun _ => (2*d .equal)^2)) ?_ ?_
    · apply umean_mono
      intro ij
      rw [sq]
      exact mul_le_mul (min_le_right _ _) (min_le_right _ _)
        (nn (mul_nonneg hr (hb _))) (by positivity)
    · rw [z]
      unfold price clip
      rw [min_eq_right h,add_mul,div_mul_cancel₀ _ (by positivity)]
      exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr h) (by positivity))
#print axioms jointGuard
end Short2755.Primary.Shared
