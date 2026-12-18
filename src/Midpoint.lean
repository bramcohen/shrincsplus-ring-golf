import Pooled
namespace Short2755.Primary.RepairPool
open Shared
set_option maxHeartbeats 4000000

-- The derivative of price is linear up to the clip and constant after.
-- The clipped midpoint dominates its average across a repair increment.
theorem midpoint {x y : ℚ} (hy : 0 ≤ y) :
    price (x+y) - price x ≤ y * clip (x+y/2)/(2*d .equal) := by
  have hd := (repricing .equal).1
  rcases le_total (x+y/2) (2*d .equal) with h|h
  · have hx : x ≤ 2*d .equal := by linarith only [h,hy]
    have a := optimal (x:=x+y) (y:=x+y) le_rfl
    rw [show clip (x+y/2) = x+y/2 from min_eq_left h]
    apply (sub_le_sub a (le_refl (price x))).trans
    unfold price clip
    rw [min_eq_left hx]
    field_simp
    exact le_of_eq (by ring)
  · have hc : clip x ≤ x+y := (min_le_left _ _).trans (le_add_of_nonneg_right hy)
    rw [show clip (x+y/2) = 2*d .equal from min_eq_right h]
    rw [mul_div_cancel_right₀ y (by positivity : 2*d .equal ≠ 0)]
    have a := optimal hc
    unfold price at a ⊢
    linarith only [a]

-- Can either pay the full pooled midpoint increment or the increment
-- of the path diagonal plus the capped partner cost. No extra pairs.
theorem compareMethods (ps : List Growth) (y : ℚ)
    (eq : gross (full ps) = gross (old ps)+y) (hy : 0 ≤ y) :
    price (gross (full ps)) ≤ price (gross (old ps)) +
      min (y*clip (gross (old ps)+y/2)/(2*d .equal))
        (diag (full ps) - diag (old ps) + min (newCross ps) (spare ps)/(4*d .equal)) := by
  rw [← min_add_add_left,le_min_iff]
  constructor
  · rw [eq]
    linarith only [midpoint (x:=gross (old ps)) hy]
  · rw [identity]
    linarith only [exposureCap ps]
#print axioms midpoint
#print axioms compareMethods
end Short2755.Primary.RepairPool
