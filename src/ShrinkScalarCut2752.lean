import ShrinkWindow2752

/-! Shrink2752.md, One final division. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Convolution
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem cut_scalar {b p t r s : Nat} (hr : r < 20) (hs : s < 4)
    (h : Bounded b p t 72) :
    Cut b (19+s) (b^19*(p/b^r)) t (p/b^(r+s) % b^48) := by
  have low : Bounded b (p/b^r) t s := by
    intro i hi
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    exact h _ (by omega)
  have mid : Bounded b (p/b^(r+s)) t 48 := by
    intro i hi
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    exact h _ (by omega)
  refine ⟨b^19*(p/b^r % b^s), (p/b^(r+s))/b^48, ?_, ?_, low_bound mid⟩
  · rw [Nat.mod_add_div, Nat.pow_add b r s, ← Nat.div_div_eq_div_mul,
      Nat.pow_add b 19 s, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]
  · rw [units_add, Nat.mul_add]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (low_bound low))
    rw [Nat.mul_left_comm (b^19) t]
    exact Nat.le_add_left _ _

#print axioms cut_scalar
end Uniform2754.ChainDetailed.Product.CellCommon.Convolution
