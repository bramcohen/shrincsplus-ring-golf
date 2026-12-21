import Uniform2754IncompleteSideWideRates

namespace Uniform2754.SideEval.Wide
set_option maxHeartbeats 1600000

theorem paidSize (L stop j x h i c : ℕ) :
    paid L stop j x h i c ≤ c * 2^(j-i) := by
  induction h generalizing i c with
  | zero => simp [paid]
  | succ h ih =>
    simp only [paid]
    split
    · exact le_rfl
    rename_i he
    let t := count L stop j x i
    have le : t ≤ c := le_of_not_ge (fun a => he (Or.inl a))
    have r : 2^(j-(i+1)) ≤ 2^(j-i) := Nat.pow_le_pow_right (by decide) (by omega)
    have e := (ih (i+1) (c-t)).trans (Nat.mul_le_mul_left _ r)
    refine (Nat.add_le_add_left e _).trans ?_
    change t * 2^(j-i) + _ ≤ _
    rw [←Nat.add_mul,Nat.add_sub_of_le le]

theorem paidFactor (L stop j x h i c : ℕ) :
    2^(j+1-(i+h)) ∣ paid L stop j x h i c := by
  induction h generalizing i c with
  | zero => simp [paid]
  | succ h ih =>
    have d (a : ℕ) : 2^(j+1-(i+(h+1))) ∣ a*2^(j-i) :=
      dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    simp only [paid]
    split
    · exact d _
    refine dvd_add (d _) ?_
    rw [show i+(h+1) = i+1+h by omega]
    exact ih _ _

theorem rateBits {c top : ℕ} (hc : c < 2^top) (L stop j x h : ℕ) :
    paid L stop j x h 0 c < 2^(j+top) ∧
    paid L stop j x h 0 c % 2^(j+1-h) = 0 := by
  constructor
  · refine (paidSize _ _ _ _ _ _ _).trans_lt ?_
    rw [Nat.sub_zero,add_comm,pow_add]
    exact Nat.mul_lt_mul_of_pos_right hc (by positivity)
  · exact Nat.mod_eq_zero_of_dvd (by simpa using paidFactor L stop j x h 0 c)

#print axioms rateBits
end Uniform2754.SideEval.Wide
