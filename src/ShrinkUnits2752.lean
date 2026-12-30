import Uniform2752FinalPProductCellCommon

/-! Shrink2752.md, One final division. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Convolution
set_option autoImplicit false
set_option maxHeartbeats 1800000

def units (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1 + b*units b n

theorem units_add (b n m : Nat) :
    units b (n+m) = units b n + b^n*units b m := by
  induction n with
  | zero => simp [units]
  | succ n ih =>
    rw [Nat.succ_add, units, ih, units, Nat.pow_succ', Nat.mul_add,
      Nat.mul_assoc, Nat.add_assoc]

theorem units_pow (b n : Nat) (hb : 0 < b) :
    (b-1)*units b n + 1 = b^n := by
  induction n with
  | zero => simp [units]
  | succ n ih =>
    rw [units, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.pow_succ',
      ← ih, Nat.mul_add b, Nat.mul_one]
    omega

theorem units_lt {b a : Nat} (ha : a < b) (n : Nat) : a*units b n < b^n := by
  have h := Nat.mul_le_mul_right (units b n) (show a ≤ b-1 by omega)
  have he := units_pow b n (by omega)
  omega

theorem units_div (b n : Nat) (hb : 1 < b) : units b n = (b^n-1)/(b-1) := by
  rw [← units_pow b n (by omega), Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]

#print axioms units_add
#print axioms units_pow
#print axioms units_lt
#print axioms units_div
end Uniform2754.ChainDetailed.Product.CellCommon.Convolution
