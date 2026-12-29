import Uniform2752InteriorBandLevelValue
import Uniform2752InteriorBandBatch

/-! Compare a batch price with the exact level before rounding.
The algorithm chooses k at R, so the choice is held fixed here. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset RootElim _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem level_eq (R m k N c i z : ℕ) (u : ℚ) (hz : z ≤ k) (live : N = 0 → k = 0) :
    (Nat.choose (i+z) i : ℚ) *
      ((fallNat R (m+k) / (2048:ℚ)^(m+k) * u / ↑(∏ j ∈ range k, (c-8*j))) *
       (k.descFactorial z * ((3*N : ℚ)^(k-z) * (3*1024)^z))) / 26^(i+z) =
      u / 26^i * levelValue R m k N c i z := by
  have p : 0 < (divisor N : ℚ) := by
    exact_mod_cast (show 0 < divisor N from lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _))
  rw [levelValue,← mul_div_assoc,rawNum,rawDen]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply (eq_div_iff (pow_pos p z).ne').mpr
  have e := factors N k z hz live
  rw [pow_add (26:ℚ) i z]
  calc
    _ = (Nat.choose (i+z) i : ℚ) * (fallNat R (m+k) / (2048:ℚ)^(m+k) * u /
        ↑(∏ j ∈ range k, (c-8*j))) * k.descFactorial z *
        (((3:ℚ)*N)^(k-z) * (3*1024)^z * (divisor N : ℚ)^z) / (26^i*26^z) := by ring
    _ = _ := by rw [e]; field_simp

#print axioms level_eq
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
