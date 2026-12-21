import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
/-!
UNTESTED (not built by the author).

The tariff inequality of the digit rows at a shared scale.  If the row denominators `D x` divide the scale, the price
`T x * (scale / D x)` satisfies `T x * scale = price x * D x`; `common_scale` produces such a scale (the product of the
denominators) with the matching prices, so the tariff inequality `T x * scale <= price x * D x` holds for every row
with equality.  No `sorry`.
-/
open Finset
namespace LightTariffPrice

theorem price_eq (T D scale : ℕ) (hdvd : D ∣ scale) : T * scale = (T * (scale / D)) * D := by
  obtain ⟨c, rfl⟩ := hdvd
  rcases Nat.eq_zero_or_pos D with h | h
  · subst h; simp
  · rw [Nat.mul_div_cancel_left c h]
    ring

theorem common_scale {ι : Type*} [DecidableEq ι] (s : Finset ι) (T D : ι → ℕ) (hD : ∀ x ∈ s, 0 < D x) :
    ∃ (scale : ℕ) (price : ι → ℕ), 0 < scale ∧ ∀ x ∈ s, T x * scale = price x * D x := by
  refine ⟨∏ y ∈ s, D y, fun x => T x * ∏ y ∈ s.erase x, D y, ?_, ?_⟩
  · exact Finset.prod_pos hD
  · intro x hx
    rw [← Finset.mul_prod_erase s D hx]
    ring

#print axioms price_eq
#print axioms common_scale
end LightTariffPrice
