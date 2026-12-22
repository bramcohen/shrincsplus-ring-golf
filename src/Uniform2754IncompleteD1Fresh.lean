import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

namespace Uniform2754.D1.Fresh

/-- The part of a history weight depending on the population size during a
run in which the consumed count only increases. -/
def basis (u : ℚ) (q c : ℕ) := ((u-1)/u)^q * (q.descFactorial c : ℚ)

theorem seed (u : ℚ) (hu : 1 < u) (q k : ℕ) :
    (q.choose k : ℚ) * (1/u)^k * ((u-1)/u)^(q-k) =
      basis u q k * (1 / ((k.factorial : ℚ) * (u-1)^k)) := by
  unfold basis
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  by_cases h : k ≤ q
  · have pos : 0 < u := lt_trans zero_lt_one hu
    have sub : 0 < u-1 := sub_pos.mpr hu
    have fac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [show ((u-1)/u)^q = ((u-1)/u)^k * ((u-1)/u)^(q-k) by
      rw [←pow_add,Nat.add_sub_of_le h],div_pow,div_pow (u-1) u k]
    field_simp
    rw [one_pow,mul_one]
  simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

theorem extend (u : ℚ) (q c a : ℕ) :
    basis u q c * ((q-c).descFactorial a : ℚ) = basis u q (c+a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.descFactorial_succ,Nat.cast_mul,←Nat.add_assoc,mul_comm (((q-c-a : ℕ)) : ℚ),
      ←mul_assoc,ih,Nat.sub_sub]
    unfold basis
    rw [Nat.descFactorial_succ,Nat.cast_mul]
    ring

theorem reset (u : ℚ) (q c k : ℕ) (hk : k ≤ c) :
    basis u q c = basis u q k * ((q-k).descFactorial (c-k) : ℚ) := by
  rw [extend,Nat.add_sub_of_le hk]

#print axioms seed
#print axioms reset
end Uniform2754.D1.Fresh
