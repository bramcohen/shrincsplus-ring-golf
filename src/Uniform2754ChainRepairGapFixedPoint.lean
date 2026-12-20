import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Floor

/-! Binary powering with upward rounding after every multiply and square. -/
namespace Uniform2754.GapFixed

def unit : ℕ := 2^80
def read (a : ℕ) : ℚ := (a : ℚ)/unit
def mul (a b : ℕ) : ℕ := (a*b + unit - 1)/unit

theorem unitPos : (0 : ℚ) < unit := by norm_num [unit]
theorem nn (a : ℕ) : 0 ≤ read a := div_nonneg (Nat.cast_nonneg _) unitPos.le
theorem one : read unit = 1 := div_self unitPos.ne'

def up (x : ℚ) : ℕ := ⌈x * unit⌉₊

theorem up_le (x : ℚ) : x ≤ read (up x) :=
  (le_div_iff₀ unitPos).mpr (Nat.le_ceil _)

theorem mul_le (a b : ℕ) : read a * read b ≤ read (mul a b) := by
  have hd : 0 < unit := by decide
  have h : a*b ≤ (a*b+unit-1)/unit*unit := by
    have eq := Nat.div_add_mod (a*b+unit-1) unit
    have lt := Nat.mod_lt (a*b+unit-1) hd
    rw [Nat.mul_comm unit] at eq
    omega
  have cast : (a : ℚ)*b ≤ (mul a b : ℚ)*unit := by
    unfold mul
    exact_mod_cast h
  unfold read
  rw [div_mul_div_comm, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ unitPos).mpr cast) unitPos.le

def loop (acc a n : ℕ) : ℕ :=
  if n = 0 then acc
  else loop (if n%2=1 then mul acc a else acc) (mul a a) (n/2)
termination_by n
decreasing_by omega

def power (a n : ℕ) := loop unit a n

theorem loop_le (n acc a : ℕ) : read acc * read a ^ n ≤ read (loop acc a n) := by
  induction n using Nat.strong_induction_on generalizing acc a with
  | h n ih =>
    rw [loop]
    split
    · subst n; simp
    have step : read acc * read a ^ (n%2) ≤ read (if n%2=1 then mul acc a else acc) := by
      split
      · rename_i h
        rw [h,pow_one]
        exact mul_le _ _
      · rw [show n%2 = 0 by omega,pow_zero,mul_one]
    have sq : read a ^ 2 ≤ read (mul a a) := by rw [pow_two]; exact mul_le _ _
    have eq : read a ^ n = read a ^ (n%2) * (read a ^ 2) ^ (n/2) := by
      rw [← pow_mul,← pow_add,Nat.mod_add_div]
    rw [eq,← mul_assoc]
    exact (mul_le_mul step (pow_le_pow_left₀ (pow_nonneg (nn a) 2) sq _)
      (pow_nonneg (pow_nonneg (nn a) _) _) (nn _)).trans (ih (n/2) (by omega) _ _)

theorem power_le (a n : ℕ) : read a ^ n ≤ read (power a n) := by
  simpa only [one,one_mul,power] using loop_le n unit a

#print axioms mul_le
#print axioms power_le
end Uniform2754.GapFixed
