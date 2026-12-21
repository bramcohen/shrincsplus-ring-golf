import Uniform2754IncompleteD1Fresh

namespace Uniform2754.D1.Fresh

/-- Ratio of available ordered draws, relative to a common population. -/
def ratio (q Q k c : ℕ) : ℚ :=
  ((q-k).descFactorial (c-k) : ℚ) / (Q-k).descFactorial (c-k)

theorem ratio_apply (q Q k c : ℕ) (h : c ≤ Q) :
    ratio q Q k c * ((Q-k).descFactorial (c-k) : ℚ) =
      ((q-k).descFactorial (c-k) : ℚ) := by
  have pos : (0:ℚ) < (Q-k).descFactorial (c-k) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (Nat.sub_le_sub_right h k)
  exact div_mul_cancel₀ _ pos.ne'

theorem ratio_extend (q Q k c a : ℕ) (hk : k ≤ c) (hc : c+a ≤ Q) :
    ratio q Q k (c+a) * ((Q-c).descFactorial a : ℚ) =
      ratio q Q k c * ((q-c).descFactorial a : ℚ) := by
  have pos : (0:ℚ) < (Q-k).descFactorial (c-k) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : c-k ≤ Q-k)
  have split (n : ℕ) :
      ((n-k).descFactorial (c-k) : ℚ) * ((n-c).descFactorial a : ℚ) =
        ((n-k).descFactorial (c+a-k) : ℚ) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.descFactorial_succ,Nat.cast_mul,mul_comm (((n-c-a : ℕ)) : ℚ),←mul_assoc,
        ih (by omega),show c+a.succ-k = (c+a-k)+1 by omega,Nat.descFactorial_succ,
        Nat.cast_mul,show n-c-a = n-k-(c+a-k) by omega,mul_comm]
  apply mul_right_cancel₀ pos.ne'
  rw [mul_assoc,mul_comm (((Q-c).descFactorial a : ℚ)),split,ratio_apply _ _ _ _ hc,
      mul_right_comm _ _ (((Q-k).descFactorial (c-k) : ℚ)),ratio_apply _ _ _ _ (by omega),split]

theorem transfer (u : ℚ) (q Q k c : ℕ) (hk : k ≤ c) (hc : c ≤ Q) :
    basis u q k * ratio q Q k c * ((Q-k).descFactorial (c-k) : ℚ) = basis u q c := by
  rw [mul_assoc,ratio_apply _ _ _ _ hc,←reset _ _ _ _ hk]

#print axioms ratio_extend
#print axioms transfer
end Uniform2754.D1.Fresh
