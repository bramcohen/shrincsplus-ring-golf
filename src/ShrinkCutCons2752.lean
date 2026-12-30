import ShrinkShiftList2752

/-! Shrink2752.md, One final division. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Convolution
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem cut_cons {b s f x a y c z m v : Nat} (hs : s < 4)
    (head : Cut b (19+s) x a y) (tail : Cut b (19+s) (z+c*units b 70) m v) :
    Cut b (19+s) (x+z+(f+c)*units b 70) (f+a+m) (f*units b 48+y+v) := by
  have flat := cut_scale f (cut_flat b s hs)
  rw [Nat.mul_one] at flat
  rw [show x+z+(f+c)*units b 70 = f*units b 70+x+(z+c*units b 70) by
    rw [Nat.add_mul, Nat.add_add_add_comm, Nat.add_comm x]]
  exact cut_add (cut_add flat head) tail

#print axioms cut_cons

theorem panel_units (n : Nat) : rep144 n = units R144 n := by
  exact (units_div R144 n (by decide)).symm

theorem mask_window (p n : Nat) :
    (p >>> (144*n)) &&& panelMask = p/R144^n % R144^48 := by
  rw [panelMask_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

#print axioms panel_units
#print axioms mask_window
end Uniform2754.ChainDetailed.Product.CellCommon.Convolution
