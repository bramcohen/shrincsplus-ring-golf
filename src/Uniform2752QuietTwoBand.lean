import Uniform2752QuietUpper
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000
theorem Ui_ge_floor (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) (b L k : ℕ) (v : ℕ → ℕ)
  (hv : Le (vsmul k (cnt b L)) v) (hb : 1 ≤ b) (r : ℕ) (hr : r < 2049) :
  k * (2 ^ cs.length * L / 2049) ≤ Ui cs v r := by
 have h1 := Ui_le cs hv r hr
 rw [Ui_smul] at h1
 have h2 := (Ui_cnt_bounds cs hcs b L r hb hr).1
 exact le_trans (Nat.mul_le_mul_left k h2) h1
#print axioms Ui_ge_floor
end Short2755.Primary.RootGame.Alias29.Reentry
