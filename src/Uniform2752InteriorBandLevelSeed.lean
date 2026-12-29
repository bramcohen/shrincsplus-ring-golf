import Uniform2752InteriorBandLevelValue

/-! The numerator and denominator carried by the small-site
selection loop, regardless of its stopping criterion. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset
set_option autoImplicit false

theorem seed (R m N c : ℕ) : rawNum R m 0 N = fallNat R m ∧ rawDen m 0 c = 2048^m := by
  simp [rawNum,rawDen]

theorem advance_num (R m k N : ℕ) :
    rawNum R m (k+1) N = rawNum R m k N * ((R-m-k)*3*N) := by
  rw [rawNum,rawNum,fallNat,fallNat,← Nat.add_assoc,prod_range_succ,pow_succ,
    Nat.sub_sub]
  ring

theorem advance_den (m k c : ℕ) :
    rawDen m (k+1) c = rawDen m k c * (2048*(c-8*k)) := by
  rw [rawDen,rawDen,← Nat.add_assoc,prod_range_succ,pow_succ]
  ring

theorem den_pos (m k c : ℕ) (ok : ∀ j < k, 8*j < c) : 0 < rawDen m k c :=
  Nat.mul_pos (by positivity) (prod_pos fun j hj => Nat.sub_pos_of_lt (ok j (mem_range.mp hj)))

theorem value_zero (R m k N c i : ℕ) :
    levelValue R m k N c i 0 = (rawNum R m k N : ℚ) / rawDen m k c := by
  simp [levelValue]

#print axioms advance_num
#print axioms advance_den
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
