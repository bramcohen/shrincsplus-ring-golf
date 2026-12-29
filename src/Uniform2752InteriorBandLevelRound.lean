import Uniform2752InteriorBandLevelPeak
import Uniform2752InteriorBandLevelSeed
import Uniform2752InteriorBandRoundPrice

/-! Simulate an exact numerator and denominator through the
level scan and apply the one final upward rounding. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Uniform2752InteriorBandValue
set_option autoImplicit false

structure Cell (R m k N c i z a b : ℕ) : Prop where
  pos : 0 < b
  eq : levelValue R m k N c i z = (a : ℚ) / b

variable {R m k N c i z a b : ℕ}

theorem init_cell (ok : ∀ j < k, 8*j < c) :
    Cell R m k N c i 0 (rawNum R m k N) (rawDen m k c) :=
  ⟨den_pos _ _ _ ok,value_zero _ _ _ _ _ _⟩

theorem Cell.step (h : Cell R m k N c i z a b) :
    Cell R m k N c i (z+1) (a * ratioNum k i z) (b * ratioDen N z) := by
  have p : 0 < ratioDen N z := Nat.mul_pos (Nat.succ_pos _) (lt_of_lt_of_le
    (by decide : 0 < 1) (le_max_left _ _))
  refine ⟨Nat.mul_pos h.pos p,?_⟩
  have eq := ratio_step R m k N c i z
  rw [h.eq] at eq
  rw [← eq_div_iff (by positivity : (ratioDen N z : ℚ) ≠ 0)] at eq
  rw [eq,Nat.cast_mul,Nat.cast_mul,div_mul_eq_mul_div,div_div]

theorem Cell.round (h : Cell R m k N c i z a b) (s : ℕ) (ps : 0 < s) :
    levelValue R m k N c i z ≤ (cdiv (a*s) b : ℚ) / s := by
  have e := Later.Fees.round_up (a*s) b h.pos
  rw [h.eq,le_div_iff₀ (by positivity),div_mul_eq_mul_div,← Nat.cast_mul]
  exact e

theorem Cell.tail (h : Cell R m k N c i z a b) (s : ℕ) (ps : 0 < s)
    (before : ∀ j, 7-i ≤ j → j < z → ratioDen N j ≤ ratioNum k i j)
    (stop : ratioNum k i z ≤ ratioDen N z)
    (t : ℕ) (sat : 7 ≤ i+t) :
    levelValue R m k N c i t ≤ (cdiv (a*s) b : ℚ) / s :=
  (peak_bound R m k N c i (7-i) z before stop t (by omega)).trans (h.round s ps)

#print axioms Cell.tail
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
