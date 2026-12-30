import ShrinkCut2752

/-! Shrink2752.md, One final division. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Convolution
set_option autoImplicit false
set_option maxHeartbeats 1800000

def Bounded (b p t n : Nat) : Prop := ∀ i < n, p / b^i % b ≤ t

theorem low_bound {b p t n : Nat} (h : Bounded b p t n) :
    p % b^n ≤ t*units b n := by
  induction n generalizing p with
  | zero => simp [units, Nat.mod_one]
  | succ n ih =>
    have h0 := h 0 (by omega)
    rw [Nat.pow_zero, Nat.div_one] at h0
    have h1 : Bounded b (p/b) t n := by
      intro i hi
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      exact h (i+1) (by omega)
    rw [Nat.pow_succ', Nat.mod_mul, units, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm t b]
    exact Nat.add_le_add h0 (Nat.mul_le_mul_left _ (ih h1))

theorem cut_shift {b p t r s : Nat} (hr : r < 20) (hs : s < 4)
    (h : Bounded b p t 72) :
    Cut b (19+s) (p*b^(19-r)) t (p/b^(r+s) % b^48) := by
  have he : 19+s = 19-r+(r+s) := by omega
  have low := low_bound (n := r+s) (b := b) (p := p) (t := t)
    (fun i hi => h i (by omega))
  have mid : Bounded b (p/b^(r+s)) t 48 := by
    intro i hi
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    exact h _ (by omega)
  refine ⟨b^(19-r)*(p % b^(r+s)), (p/b^(r+s))/b^48, ?_, ?_, low_bound mid⟩
  · rw [Nat.mod_add_div, he, Nat.pow_add b (19-r) (r+s), Nat.mul_assoc,
      ← Nat.mul_add, Nat.mod_add_div, Nat.mul_comm]
  · rw [he, units_add, Nat.mul_add]
    apply Nat.le_trans (Nat.mul_le_mul_left _ low)
    rw [Nat.mul_left_comm (b^(19-r)) t]
    exact Nat.le_add_left _ _

theorem cut_flat (b s : Nat) (hs : s < 4) :
    Cut b (19+s) (units b 70) 1 (units b 48) := by
  refine ⟨units b (19+s), units b (3-s), ?_, by simp, by simp⟩
  rw [show 70 = 19+s+(48+(3-s)) by omega, units_add, units_add b 48]

#print axioms low_bound
#print axioms cut_shift
#print axioms cut_flat
end Uniform2754.ChainDetailed.Product.CellCommon.Convolution
