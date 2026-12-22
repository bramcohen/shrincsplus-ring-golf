import Uniform2754LightAutoUnits

/-! UNTESTED. A positive common factor cancels before rounding, including
the totalized division case where a weight denominator vanishes. -/
namespace Uniform2754.LightRecordCeiling

private theorem ceil_test (n d a : ℕ) (hd : 0 < d) :
    (n+d-1)/d ≤ a ↔ n ≤ a*d := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  omega

theorem ceil_cancel (n d r : ℕ) (hr : 0 < r) :
    (r*n+r*d-1)/(r*d) = (n+d-1)/d := by
  by_cases h : d = 0
  · simp [h]
  have hd : 0 < d := Nat.pos_of_ne_zero h
  have same (a : ℕ) : (r*n+r*d-1)/(r*d) ≤ a ↔ (n+d-1)/d ≤ a := by
    rw [ceil_test _ _ _ (Nat.mul_pos hr hd), ceil_test _ _ _ hd, Nat.mul_left_comm a r d]
    exact ⟨fun le => Nat.le_of_mul_le_mul_left le hr, Nat.mul_le_mul_left r⟩
  exact Nat.le_antisymm ((same _).mpr le_rfl) ((same _).mp le_rfl)

theorem leastUnit_cancel (n d r : ℕ) (w s : ℕ × ℕ) (hr : 0 < r) :
    leastUnit (r*n, r*d) w s = leastUnit (n,d) w s := by
  simp only [leastUnit, Nat.mul_assoc]
  exact ceil_cancel _ _ r hr

#print axioms leastUnit_cancel
end Uniform2754.LightRecordCeiling
