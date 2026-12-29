import Uniform2752InteriorBandLevelValue

/-! Each step of the level table uses an integer numerator and
denominator for the exact ratio of consecutive terms. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
set_option autoImplicit false

theorem split_succ (i z : ℕ) :
    (i+(z+1)).choose i * (z+1) = (i+z).choose i * (i+z+1) := by
  have sym (t : ℕ) : (i+t).choose i = (i+t).choose t := by
    simpa using Nat.choose_symm (show t ≤ i+t by omega)
  rw [sym,sym,← Nat.add_assoc,Nat.choose,add_mul,Nat.choose_succ_right_eq]
  rw [Nat.add_sub_cancel]
  ring

def ratioNum (k i z : ℕ) := (i+z+1)*(k-z)*1024
def ratioDen (N z : ℕ) := (z+1)*divisor N

theorem ratio_step (R m k N c i z : ℕ) :
    levelValue R m k N c i (z+1) * ratioDen N z =
      levelValue R m k N c i z * ratioNum k i z := by
  have d : 0 < (divisor N : ℚ) := by
    exact_mod_cast (show 0 < divisor N from lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _))
  have e : ((i+(z+1)).choose i : ℚ) * (z+1) = ((i+z).choose i : ℚ) * (i+z+1) := by
    exact_mod_cast split_succ i z
  rw [levelValue,levelValue,ratioDen,ratioNum,Nat.descFactorial_succ]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ]
  generalize (rawNum R m k N : ℚ) / rawDen m k c = a
  calc
    _ = (((i+(z+1)).choose i : ℚ) * (z+1)) *
        (a * (↑(k-z) : ℚ) * k.descFactorial z * 1024^z * 1024 / (divisor N : ℚ)^z) := by
          field_simp
    _ = _ := by rw [e]; ring

#print axioms ratio_step
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
