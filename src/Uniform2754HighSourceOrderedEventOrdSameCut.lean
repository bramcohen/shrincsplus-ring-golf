import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
/-!
The same-cut reduction, pure real inequalities (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports only two Mathlib modules (no `Mathlib` umbrella), independent of the Site chain.

Cut `Z(S)` and `Z(empty)` at the same site and sum over the same boundary states `b`: `Z(S) = sum_b A_b`, `Z(empty) = sum_b L_b`.
A termwise bound `A_b <= c * L_b` gives `Z(S) <= c * Z(empty)`.

* `sum_le_of_termwise`  : `(forall b in s, a b <= c * l b) -> sum a <= c * sum l`.
* `sum_le_of_termwise3` : the three-state case `Fin 3` (empty, first of a run, later in a run).
* `step_of_same_cut`    : if `Z <= sum U_b`, `sum L_b <= G`, `U_b <= Phi * L_b`, `0 <= Phi` then `Z <= G * Phi`.
* `step_of_same_cut3`   : the `Fin 3` form with explicit `U 0 + U 1 + U 2`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
noncomputable section

theorem sum_le_of_termwise {ι : Type*} (s : Finset ι) (a l : ι → ℝ) (c : ℝ)
    (h : ∀ b ∈ s, a b ≤ c * l b) : ∑ b ∈ s, a b ≤ c * ∑ b ∈ s, l b := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

theorem sum_le_of_termwise3 (a l : Fin 3 → ℝ) (c : ℝ) (h : ∀ b, a b ≤ c * l b) :
    a 0 + a 1 + a 2 ≤ c * (l 0 + l 1 + l 2) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  linarith

theorem step_of_same_cut {ι : Type*} (s : Finset ι) (U L : ι → ℝ) {Z G Phi : ℝ}
    (hZ : Z ≤ ∑ b ∈ s, U b) (hG : ∑ b ∈ s, L b ≤ G) (hU : ∀ b ∈ s, U b ≤ Phi * L b) (hPhi : 0 ≤ Phi) :
    Z ≤ G * Phi := by
  have h1 : ∑ b ∈ s, U b ≤ Phi * ∑ b ∈ s, L b := sum_le_of_termwise s U L Phi hU
  have h2 : Phi * ∑ b ∈ s, L b ≤ Phi * G := mul_le_mul_of_nonneg_left hG hPhi
  calc Z ≤ ∑ b ∈ s, U b := hZ
    _ ≤ Phi * ∑ b ∈ s, L b := h1
    _ ≤ Phi * G := h2
    _ = G * Phi := mul_comm _ _

theorem step_of_same_cut3 (U L : Fin 3 → ℝ) {Z G Phi : ℝ}
    (hZ : Z ≤ U 0 + U 1 + U 2) (hG : L 0 + L 1 + L 2 ≤ G) (hU : ∀ b, U b ≤ Phi * L b) (hPhi : 0 ≤ Phi) :
    Z ≤ G * Phi := by
  have h1 := sum_le_of_termwise3 U L Phi hU
  have h2 : Phi * (L 0 + L 1 + L 2) ≤ Phi * G := mul_le_mul_of_nonneg_left hG hPhi
  calc Z ≤ U 0 + U 1 + U 2 := hZ
    _ ≤ Phi * (L 0 + L 1 + L 2) := h1
    _ ≤ Phi * G := h2
    _ = G * Phi := mul_comm _ _

#print axioms sum_le_of_termwise
#print axioms sum_le_of_termwise3
#print axioms step_of_same_cut
#print axioms step_of_same_cut3
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
