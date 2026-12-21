import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Positivity
/-!
UNTESTED (not built by the author).

The digit conditions of the b7 sources without a ceiling: `3999 * ceil(2^144 * G) <= L` follows from
`2^144 * G <= L / 3999` (natural division), and `ceil(2^144 * G) <= L` from `2^144 * G <= L`.  So the generator can
check the plain comparison of the rational row sum against the packed digit.  No `sorry`.
-/
namespace LightDigitCeil

theorem terminal_digit (G : ℚ) (L : ℕ) (h : (2 : ℚ)^144 * G ≤ ((L / 3999 : ℕ) : ℚ)) :
    3999 * ⌈(2 : ℚ)^144 * G⌉₊ ≤ L := by
  have h1 : ⌈(2 : ℚ)^144 * G⌉₊ ≤ L / 3999 := Nat.ceil_le.mpr h
  calc 3999 * ⌈(2 : ℚ)^144 * G⌉₊ ≤ 3999 * (L / 3999) := Nat.mul_le_mul_left _ h1
    _ ≤ L := Nat.mul_div_le L 3999

theorem first_digit (G : ℚ) (L : ℕ) (h : (2 : ℚ)^144 * G ≤ (L : ℚ)) :
    ⌈(2 : ℚ)^144 * G⌉₊ ≤ L :=
  Nat.ceil_le.mpr h

#print axioms terminal_digit
#print axioms first_digit
end LightDigitCeil
