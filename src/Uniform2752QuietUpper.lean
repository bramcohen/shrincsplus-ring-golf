import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Uniform2752QuietBounds
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000
theorem Ui_le_ceiling (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) (b L K : ℕ) (v : ℕ → ℕ)
  (hv : Le v (vsmul K (cnt b L))) (hb : 1 ≤ b) (r : ℕ) (hr : r < 2049) :
  Ui cs v r ≤ K * ceiling (2 ^ cs.length * L) := by
 have h1 := Ui_le cs hv r hr
 rw [Ui_smul] at h1
 have h2 := (Ui_cnt_bounds cs hcs b L r hb hr).2
 exact le_trans h1 (Nat.mul_le_mul_left K h2)
theorem Ui_le_zero (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) (b L K k R : ℕ) (v : ℕ → ℕ)
  (hv : Le v (vsmul K (cnt b L))) (hb : 1 ≤ b) (h1 : 2049 * k ≤ b + R)
  (h2 : b + L ≤ 2049 * k + R + 1) (hbig : (R + 1) * 2 ^ cs.length ≤ 1024) (r : ℕ)
  (hr : r = 1024 ∨ r = 1025) : Ui cs v r = 0 := by
 have hr2 : r < 2049 := by omega
 have h3 := Ui_le cs hv r hr2
 rw [Ui_smul] at h3
 have h4 := Ui_cnt_zero_at cs hcs b L k R hb h1 h2 hbig r hr
 have h5 : vsmul K (Ui cs (cnt b L)) r = 0 := by
  unfold vsmul
  rw [h4, Nat.mul_zero]
 omega
#print axioms Ui_le_ceiling
#print axioms Ui_le_zero
end Short2755.Primary.RootGame.Alias29.Reentry
