import Mixed
namespace Short2755.Primary.Grid.Join.CoverageSplit.Joint
open ShrincsGolfCandidate.CodeW Shared Finset Windows Credit Coverage
noncomputable section
set_option maxHeartbeats 5000000

def proxy (x y m : ℚ) := min (min (m/(2*d .equal)) x) (min y (2*d .equal))
variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

-- Conditional on a fixed prefix. Use any upper bounds on the two
-- marginal means and the joint mean. No independence assumption here.
theorem guarded (X Y : A → ℚ) (hx : ∀ a, 0 ≤ X a) (hy : ∀ a, 0 ≤ Y a)
    {x y m : ℚ} (mx : umean A X ≤ x) (my : umean A Y ≤ y)
    (mm : umean A (fun a => X a * Y a) ≤ m) :
    umean A (fun a => cost (X a) (Y a) / (4*d .equal)) ≤ proxy x y m := by
  have hd := (repricing .equal).1
  have h (a : A) := clipped (hx a) (hy a)
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · apply (umean_mono fun a => (h a).trans
      ((min_le_left _ _).trans (min_le_left _ _))).trans
    simp only [div_eq_mul_inv,umean_mul_right]
    exact mul_le_mul_of_nonneg_right mm (by positivity)
  · exact (umean_mono fun a => (h a).trans
      ((min_le_left _ _).trans (min_le_right _ _))).trans mx
  · exact (umean_mono fun a => (h a).trans
      ((min_le_right _ _).trans (min_le_left _ _))).trans my
  · exact (umean_mono fun a => (h a).trans
      ((min_le_right _ _).trans (min_le_right _ _))).trans (umean_const A _).le

theorem sharedGuard (X : A → ℚ) (hx : ∀ a, 0 ≤ X a)
    {s t : ℚ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    umean A (fun a => cost (s * X a) (t * X a) / (4*d .equal)) ≤
      proxy (s * umean A X) (t * umean A X) (s*t * umean A (fun a => X a ^ 2)) := by
  apply guarded (fun a => s * X a) (fun a => t * X a)
    (fun a => mul_nonneg hs (hx a)) (fun a => mul_nonneg ht (hx a))
    (umean_mul_left _ _).le (umean_mul_left _ _).le
  rw [← umean_mul_left]
  exact (umean_congr fun a => by ring).le

theorem distinctGuards (X : A → ℚ) (Y : B → ℚ) (hx : ∀ a, 0 ≤ X a) (hy : ∀ b, 0 ≤ Y b) :
    umean (A × B) (fun a => cost (X a.1) (Y a.2) / (4*d .equal)) ≤
      proxy (umean A X) (umean B Y) (umean A X * umean B Y) := by
  apply guarded (fun a : A × B => X a.1) (fun a => Y a.2)
    (fun a => hx a.1) (fun a => hy a.2)
  · rw [umean_prod]; simp only [umean_const,le_refl]
  · rw [umean_prod]; exact (umean_const A (umean B Y)).le
  · rw [umean_prod]; simp only [umean_mul_left,umean_mul_right,le_refl]
#print axioms guarded
#print axioms sharedGuard
#print axioms distinctGuards
end
end Short2755.Primary.Grid.Join.CoverageSplit.Joint
