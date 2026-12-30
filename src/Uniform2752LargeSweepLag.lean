import Alias29ContactsBits
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Rat

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

/-- The extra numerator beyond a base of one. There is no excess on
an impossible transition or after ten turns. Use only at positive lag. -/
def lagExtra (x n y : ℕ) : ℕ :=
  if n ≤ 10 ∧ (fiber x n y).Nonempty then 2^(11-n)-1 else 0

theorem lag_bound (x n y : ℕ) :
    (fiber x n y).card * 2048 ≤ (1 + lagExtra x n y) * 2^n := by
  by_cases late : 11 ≤ n
  · have h := (Nat.mul_le_mul_right (2^11) (fiberCap x n y)).trans
      (ceilingPower late le_rfl)
    simpa [lagExtra,show ¬ n ≤ 10 by omega] using h
  by_cases reach : (fiber x n y).Nonempty
  · have low : n ≤ 10 := by omega
    have single : (fiber x n y).card ≤ 1 := by
      have h := (Nat.mul_le_mul_right (2^n) (fiberCap x n y)).trans
        (ceilingPower (le_refl n) (by omega))
      exact Nat.le_of_mul_le_mul_right (by simpa only [one_mul] using h)
        (by positivity : 0 < (2:ℕ)^n)
    have shift : 1 + (2^(11-n)-1) = (2:ℕ)^(11-n) := by
      have : 0 < (2:ℕ)^(11-n) := by positivity
      omega
    rw [lagExtra,if_pos ⟨low,reach⟩,shift]
    rw [← pow_add,Nat.sub_add_cancel (by omega : n ≤ 11)]
    omega
  · simp [not_nonempty_iff_eq_empty.mp reach]

theorem lag_probability (x n y : ℕ) :
    ((fiber x n y).card : ℚ) / 2^n ≤ 1/2048 + (lagExtra x n y : ℚ)/2048 := by
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast lag_bound x n y

#print axioms lag_probability
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
