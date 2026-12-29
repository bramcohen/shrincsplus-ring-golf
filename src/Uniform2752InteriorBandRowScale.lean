import Uniform2752InteriorBandScalarRow

/-! Replace a row certificate at a compressed count by one
for the physical weights and the uncompressed count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X J : Type} [Fintype X] [Fintype J]

theorem uncompress {r : Row X J} {w v e : X → ℚ} {m : X → Prop} {a b : ℚ}
    (h : r.Check w m v e a b) (w0 : ∀ x, 0 ≤ w x) (v0 : ∀ x, 0 ≤ v x) (e0 : ∀ x, 0 ≤ e x)
    {s : ℚ} (s0 : 0 ≤ s) (f : X → ℚ) (up : ∀ x, f x ≤ s * w x) :
    ∃ t : Row X X, t.Check f m v e (s*a) (s*b) := by
  have le (g : X → ℚ) (g0 : ∀ x, 0 ≤ g x) :
      ∑ x, f x * g x ≤ s * ∑ x, w x * g x := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (up x) (g0 x)
  have ans := r.local_bound w0 h
  refine scalar_row f m v e _ _ v0 e0
    ((le v v0).trans (mul_le_mul_of_nonneg_left ans.1 s0)) ?_
  refine le_trans (le (fun x => if m x then v x else e x) ?_)
    (mul_le_mul_of_nonneg_left ans.2 s0)
  intro x
  split
  · exact v0 x
  exact e0 x

#print axioms uncompress
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
