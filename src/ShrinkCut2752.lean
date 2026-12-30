import ShrinkUnits2752

/-! Shrink2752.md, One final division. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Convolution
set_option autoImplicit false
set_option maxHeartbeats 1800000

def Cut (b d x a y : Nat) : Prop :=
  ∃ l h : Nat, x = l+b^d*(y+b^48*h) ∧ l ≤ a*units b d ∧ y ≤ a*units b 48

theorem cut_zero (b d : Nat) : Cut b d 0 0 0 := by
  exact ⟨0,0,by simp⟩

theorem cut_add {b d x a y z c v : Nat} (h : Cut b d x a y) (k : Cut b d z c v) :
    Cut b d (x+z) (a+c) (y+v) := by
  obtain ⟨l,p,rfl,hl,hy⟩ := h
  obtain ⟨m,q,rfl,hm,hv⟩ := k
  refine ⟨l+m,p+q,?_,?_,?_⟩
  · simp only [Nat.mul_add]
    ac_rfl
  · rw [Nat.add_mul]
    exact Nat.add_le_add hl hm
  · rw [Nat.add_mul]
    exact Nat.add_le_add hy hv

theorem cut_scale {b d x a y : Nat} (w : Nat) (h : Cut b d x a y) :
    Cut b d (w*x) (w*a) (w*y) := by
  obtain ⟨l,p,rfl,hl,hy⟩ := h
  refine ⟨w*l,w*p,?_,?_,?_⟩
  · simp only [Nat.mul_add]
    ac_rfl
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left w hl
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left w hy

theorem cut_read {b d x a y : Nat} (h : Cut b d x a y) (ha : a < b) :
    x / b^d % b^48 = y := by
  obtain ⟨l,p,rfl,hl,hy⟩ := h
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)),
    Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hl (units_lt ha d)), Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hy (units_lt ha 48))]

#print axioms cut_zero
#print axioms cut_add
#print axioms cut_scale
#print axioms cut_read
end Uniform2754.ChainDetailed.Product.CellCommon.Convolution
