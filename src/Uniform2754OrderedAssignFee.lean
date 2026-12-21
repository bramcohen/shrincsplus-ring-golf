import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
/-!
UNTESTED (not built by the author).

Piece (1) of the ordered branch of the end review (`docs/Uniform2754ChainRepairPhysicalEndReview.md`,
section "Ordered branch", dates 27-32): the assignment contribution as a definition with small lemmas.

For `i, j, h` marks assigned into `B, C, D` slots, `f = A + B + C - i - j` and `n = q + 1 - k - m - f`
free positions, the contribution, apart from the suffix coefficient `T`, shape multiplicity, forced
directions and marked fees, is

    P_f (B)_i (C)_j (D)_h (n)_(D-h) / 2048^(D-h)        (`(x)_i` the falling factorial),

and the fee of an assigned marker in a lane with lower offset `L` is `2^(-min(11, max(delta, l+L) - u))`.
`P_f`, the price of the prefix and the ordered primary owners followed by `f` assignments, stays a
parameter here.

Consumer: the ordered half of `Link.OrderedSound` (pieces (2) rolling table and (3) per-date size
cut-offs follow); nothing else uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign

/-- The number of assignments `f = A + B + C - i - j`. -/
def assignCount (A B C i j : ℕ) : ℕ := A + B + C - i - j

/-- The free positions `n = q + 1 - k - m - f`. -/
def freeSlots (q k m f : ℕ) : ℕ := q + 1 - k - m - f

/-- The assignment contribution `P_f (B)_i (C)_j (D)_h (n)_(D-h) / 2048^(D-h)`. -/
def assignFee (Pf : ℚ) (B C D i j h n : ℕ) : ℚ :=
  Pf * (B.descFactorial i : ℚ) * (C.descFactorial j : ℚ) * (D.descFactorial h : ℚ)
    * (n.descFactorial (D - h) : ℚ) / 2048 ^ (D - h)

/-- The fee of an assigned marker: `2^(-min(11, max(delta, l + L) - u))`. -/
def laneFee (delta l L u : ℕ) : ℚ := 1 / 2 ^ min 11 (max delta (l + L) - u)

theorem assignCount_add {A B C i j : ℕ} (hi : i ≤ B) (hj : j ≤ C) :
    assignCount A B C i j + i + j = A + B + C := by
  unfold assignCount
  omega

theorem assignFee_nonneg {Pf : ℚ} (hP : 0 ≤ Pf) (B C D i j h n : ℕ) :
    0 ≤ assignFee Pf B C D i j h n := by
  unfold assignFee
  have hnum : (0 : ℚ) ≤ Pf * (B.descFactorial i : ℚ) * (C.descFactorial j : ℚ) * (D.descFactorial h : ℚ)
      * (n.descFactorial (D - h) : ℚ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hP (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hden : (0 : ℚ) ≤ 2048 ^ (D - h) := pow_nonneg (by norm_num) _
  exact div_nonneg hnum hden

theorem assignFee_eq_zero_of_lt_B {Pf : ℚ} {B i : ℕ} (hB : B < i) (C D j h n : ℕ) :
    assignFee Pf B C D i j h n = 0 := by
  unfold assignFee
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hB]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div]

theorem assignFee_eq_zero_of_lt_C {Pf : ℚ} {C j : ℕ} (hC : C < j) (B D i h n : ℕ) :
    assignFee Pf B C D i j h n = 0 := by
  unfold assignFee
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hC]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div]

theorem assignFee_eq_zero_of_lt_D {Pf : ℚ} {D h : ℕ} (hD : D < h) (B C i j n : ℕ) :
    assignFee Pf B C D i j h n = 0 := by
  unfold assignFee
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hD]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div]

/-- With every `D` slot marked, the free-position factor and the power of 2048 disappear. -/
theorem assignFee_full (Pf : ℚ) (B C D i j n : ℕ) :
    assignFee Pf B C D i j D n =
      Pf * (B.descFactorial i : ℚ) * (C.descFactorial j : ℚ) * (D.descFactorial D : ℚ) := by
  unfold assignFee
  simp

theorem assignFee_mono {P P' : ℚ} (h : P ≤ P') (B C D i j h' n : ℕ) :
    assignFee P B C D i j h' n ≤ assignFee P' B C D i j h' n := by
  unfold assignFee
  have : (0 : ℚ) ≤ (B.descFactorial i : ℚ) * (C.descFactorial j : ℚ) * (D.descFactorial h' : ℚ)
      * (n.descFactorial (D - h') : ℚ) / 2048 ^ (D - h') := by positivity
  have e : ∀ x : ℚ, x * (B.descFactorial i : ℚ) * (C.descFactorial j : ℚ) * (D.descFactorial h' : ℚ)
      * (n.descFactorial (D - h') : ℚ) / 2048 ^ (D - h') =
      x * ((B.descFactorial i : ℚ) * (C.descFactorial j : ℚ) * (D.descFactorial h' : ℚ)
      * (n.descFactorial (D - h') : ℚ) / 2048 ^ (D - h')) := fun x => by ring
  rw [e, e]
  exact mul_le_mul_of_nonneg_right h this

theorem laneFee_pos (delta l L u : ℕ) : 0 < laneFee delta l L u := by
  unfold laneFee
  positivity

theorem laneFee_le_one (delta l L u : ℕ) : laneFee delta l L u ≤ 1 := by
  unfold laneFee
  rw [div_le_one (by positivity)]
  first
    | exact one_le_pow₀ (by norm_num)
    | exact one_le_pow_of_one_le (by norm_num) _

#print axioms assignCount_add
#print axioms assignFee_nonneg
#print axioms assignFee_eq_zero_of_lt_B
#print axioms assignFee_eq_zero_of_lt_C
#print axioms assignFee_eq_zero_of_lt_D
#print axioms assignFee_full
#print axioms assignFee_mono
#print axioms laneFee_pos
#print axioms laneFee_le_one

end Uniform2754.OrderedAssign
