import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-!
UNTESTED (not built by the author).

Arithmetic of the rowwise bound of the b7 source.  A row term has the shape `z / P * (c / D)` with natural numbers
`z`, `P > 0`, `c`, `D > 0`; if the fee table is scaled by `F > 0` and `c * F <= T`, then the row term is at most
`z * T / (P * D * F)`; summing over the rows with a common numerator gives the bound against `V_r / vDen`.
No `sorry`.
-/
namespace LightRowBound

theorem row_le (z P c D F T : ℕ) (hP : 0 < P) (hD : 0 < D) (hF : 0 < F) (h : c * F ≤ T) :
    (z : ℚ) / P * ((c : ℚ) / D) ≤ (z : ℚ) * T / ((P : ℚ) * D * F) := by
  have hP' : (0 : ℚ) < P := by exact_mod_cast hP
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hF' : (0 : ℚ) < F := by exact_mod_cast hF
  have h' : (c : ℚ) * F ≤ T := by exact_mod_cast h
  have e : (z : ℚ) * T / ((P : ℚ) * D * F) = (z : ℚ) / P * ((T : ℚ) / (D * F)) := by
    field_simp
  rw [e]
  have h2 : (c : ℚ) / D ≤ (T : ℚ) / (D * F) := by
    rw [div_le_div_iff₀ hD' (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h' hD'.le]
  have hz : (0 : ℚ) ≤ (z : ℚ) / P := by positivity
  exact mul_le_mul_of_nonneg_left h2 hz

theorem rows_le {ι : Type*} (s : Finset ι) (z P c D T : ι → ℕ) (F : ℕ) (hF : 0 < F)
    (hP : ∀ i ∈ s, 0 < P i) (hD : ∀ i ∈ s, 0 < D i) (h : ∀ i ∈ s, c i * F ≤ T i) :
    ∑ i ∈ s, (z i : ℚ) / P i * ((c i : ℚ) / D i) ≤ ∑ i ∈ s, (z i : ℚ) * T i / ((P i : ℚ) * D i * F) :=
  Finset.sum_le_sum fun i hi => row_le (z i) (P i) (c i) (D i) F (T i) (hP i hi) (hD i hi) hF (h i hi)

#print axioms row_le
#print axioms rows_le
end LightRowBound
