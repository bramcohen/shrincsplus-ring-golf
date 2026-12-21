import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
/-!
UNTESTED (not built by the author).

Piece (3) of the ordered branch of the end review (`docs/Uniform2754ChainRepairPhysicalEndReview.md`,
"Ordered branch", dates 33-36): the terminal assignment formula.

At review dates 33..36 take `s = 36` and `T[k,h] = table8(k,h) / h!` directly.  For `j` marked owners
and `f` other ordered contacts the contribution is

    P_f (j+f)_j T[k, j+f]        (`(x)_j` the falling factorial),

"the terminal assignment formula with the `j` reused owners put into distinct positions".  Here the
table is a parameter `t8 : N -> N -> Q` (instantiate with `Partial.table8`, nonnegative by
`ChainScalarProof.table8_nonnegative`), so this module stays light; `P_f` is a parameter as well.

Consumer: the date 33..36 band of the ordered half of `Link.OrderedSound`; it pairs with
`OrderedMenu.menu_t33` and `OrderedMenu.menu_late` (sizes) and `OrderedAssign` (dates 27..32).
Nothing else uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign

/-- `T[k,h] = table8(k,h) / h!`. -/
def tariffT (t8 : ℕ → ℕ → ℚ) (k h : ℕ) : ℚ := t8 k h / (h.factorial : ℚ)

/-- The terminal assignment contribution `P_f (j+f)_j T[k, j+f]`. -/
def terminalFee (t8 : ℕ → ℕ → ℚ) (Pf : ℚ) (k j f : ℕ) : ℚ :=
  Pf * ((j + f).descFactorial j : ℚ) * tariffT t8 k (j + f)

theorem tariffT_nonneg {t8 : ℕ → ℕ → ℚ} (h8 : ∀ k h, 0 ≤ t8 k h) (k h : ℕ) :
    0 ≤ tariffT t8 k h := by
  unfold tariffT
  exact div_nonneg (h8 k h) (Nat.cast_nonneg _)

theorem terminalFee_nonneg {t8 : ℕ → ℕ → ℚ} (h8 : ∀ k h, 0 ≤ t8 k h) {Pf : ℚ} (hP : 0 ≤ Pf)
    (k j f : ℕ) : 0 ≤ terminalFee t8 Pf k j f := by
  unfold terminalFee
  exact mul_nonneg (mul_nonneg hP (Nat.cast_nonneg _)) (tariffT_nonneg h8 k (j + f))

/-- No reused owner: the plain tariff `P_f T[k,f]`. -/
theorem terminalFee_zero (t8 : ℕ → ℕ → ℚ) (Pf : ℚ) (k f : ℕ) :
    terminalFee t8 Pf k 0 f = Pf * tariffT t8 k f := by
  unfold terminalFee
  simp

/-- No other contacts: `P_f j! T[k,j]`. -/
theorem terminalFee_no_other (t8 : ℕ → ℕ → ℚ) (Pf : ℚ) (k j : ℕ) :
    terminalFee t8 Pf k j 0 = Pf * (j.factorial : ℚ) * tariffT t8 k j := by
  unfold terminalFee
  simp [Nat.descFactorial_self]

theorem terminalFee_mono_P {t8 : ℕ → ℕ → ℚ} (h8 : ∀ k h, 0 ≤ t8 k h) {P P' : ℚ} (h : P ≤ P')
    (k j f : ℕ) : terminalFee t8 P k j f ≤ terminalFee t8 P' k j f := by
  unfold terminalFee
  have h1 : (0 : ℚ) ≤ ((j + f).descFactorial j : ℚ) * tariffT t8 k (j + f) :=
    mul_nonneg (by positivity) (tariffT_nonneg h8 k (j + f))
  calc P * ((j + f).descFactorial j : ℚ) * tariffT t8 k (j + f)
      = P * (((j + f).descFactorial j : ℚ) * tariffT t8 k (j + f)) := by ring
    _ ≤ P' * (((j + f).descFactorial j : ℚ) * tariffT t8 k (j + f)) :=
        mul_le_mul_of_nonneg_right h h1
    _ = P' * ((j + f).descFactorial j : ℚ) * tariffT t8 k (j + f) := by ring

theorem terminalFee_mono_T {t8 t8' : ℕ → ℕ → ℚ} (h : ∀ k h, t8 k h ≤ t8' k h) {Pf : ℚ}
    (hP : 0 ≤ Pf) (k j f : ℕ) : terminalFee t8 Pf k j f ≤ terminalFee t8' Pf k j f := by
  unfold terminalFee tariffT
  have h0 : (0 : ℚ) ≤ Pf * ((j + f).descFactorial j : ℚ) := mul_nonneg hP (Nat.cast_nonneg _)
  have hf : (0 : ℚ) ≤ ((j + f).factorial : ℚ) := Nat.cast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ h0
  first
    | exact div_le_div_of_nonneg_right (h k (j + f)) hf
    | (gcongr; exact h k (j + f))
    | gcongr

#print axioms tariffT_nonneg
#print axioms terminalFee_nonneg
#print axioms terminalFee_zero
#print axioms terminalFee_no_other
#print axioms terminalFee_mono_P
#print axioms terminalFee_mono_T

end Uniform2754.OrderedAssign
