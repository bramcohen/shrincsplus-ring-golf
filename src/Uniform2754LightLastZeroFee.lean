import Uniform2754LightLastSupport

/-! UNTESTED. The stage seven term comparison when the combined label is zero or the fee is zero: the term is zero, so no bound on the other factor
is needed. -/
namespace Uniform2754.LightPriceDigits

/-- UNTESTED. The `prefixSum` term is zero when the combined label is zero. -/
theorem lastTerm_zero_label (v fee : Nat) (h : v = 0) : (if v == 0 then 0 else v * fee) = 0 := by
  subst h
  rfl

/-- UNTESTED. The `prefixSum` term is zero when the fee is zero. -/
theorem lastTerm_zero_fee (v fee : Nat) (h : fee = 0) : (if v == 0 then 0 else v * fee) = 0 := by
  subst h
  by_cases hv : v == 0
  · simp [hv]
  · simp [hv]

/-- UNTESTED. The term comparison, with a zero label or a zero fee on the left needing no bound on the other factor. -/
theorem lastTerm_le_of_zero (v fee v' fee' : Nat) (h : v = 0 ∨ fee = 0) :
    (if v == 0 then 0 else v * fee) ≤ (if v' == 0 then 0 else v' * fee') := by
  rcases h with h | h
  · rw [lastTerm_zero_label v fee h]; exact Nat.zero_le _
  · rw [lastTerm_zero_fee v fee h]; exact Nat.zero_le _

/-- UNTESTED. The term comparison in the nonzero case, from bounds on both factors. -/
theorem lastTerm_le_mul (v fee V F : Nat) (hv : v ≤ V) (hf : fee ≤ F) :
    (if v == 0 then 0 else v * fee) ≤ V * F := by
  by_cases h : v == 0
  · rw [if_pos h]; exact Nat.zero_le _
  · rw [if_neg h]; exact Nat.mul_le_mul hv hf

#print axioms lastTerm_le_of_zero
#print axioms lastTerm_le_mul
end Uniform2754.LightPriceDigits
