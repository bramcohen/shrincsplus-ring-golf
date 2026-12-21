import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Upper bound for a dot product split into two digits per operand. -/
namespace Uniform2754.GapTransfer.Digits
noncomputable section
open Finset

variable {ι : Type} [Fintype ι]

def dot (a b : ι → ℝ) := ∑ i, a i * b i

/-- The two division steps can be rounded up independently.
The left input uses one scale per row, the right one per column. -/
theorem bound {r s t : ℝ} {a b x y u v : ι → ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ s * (r * x i + y i))
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ t * (r * u i + v i))
    {l m : ℝ} (hl : dot y v ≤ r*l)
    (hm : dot x v + dot y u + l ≤ r*m) :
    dot a b ≤ s*t*(r^2*(dot x u + m)) := by
  have hex :
      (∑ i, s * (r * x i + y i) * (t * (r * u i + v i))) =
      s*t*(r^2*dot x u + r*(dot x v + dot y u) + dot y v) := by
    simp only [dot, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  calc
    _ ≤ ∑ i, s * (r * x i + y i) * (t * (r * u i + v i)) := by
      exact sum_le_sum fun i _ => mul_le_mul (ha i).2 (hb i).2 (hb i).1
        ((ha i).1.trans (ha i).2)
    _ = _ := hex
    _ ≤ s*t*(r^2*dot x u + r*(dot x v + dot y u) + r*l) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) (mul_nonneg hs ht)
    _ = s*t*(r^2*dot x u + r*(dot x v + dot y u + l)) := by ring
    _ ≤ s*t*(r^2*dot x u + r*(r*m)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hr))
        (mul_nonneg hs ht)
    _ = _ := by ring

#print axioms bound
end
end Uniform2754.GapTransfer.Digits
