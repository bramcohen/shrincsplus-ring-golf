import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise

/-! ReaderPM2752. Cancel the multiplicity at fixed selector,
before combining selectors with different completion sizes. -/
namespace Uniform2752.Reader.PM
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {W C K X : Type} [Fintype W] [Fintype C] [Fintype K] [Fintype X]

theorem project_sum {R : Type} [Fintype R] (a : W ≃ C × R)
    (F : Equiv.Perm C) (g : C → ℚ) :
    (Fintype.card C : ℚ) * (∑ w, g (F (a w).1)) =
      (Fintype.card W : ℚ) * ∑ c, g c := by
  have e : (∑ w, g (F (a w).1)) = ∑ p : C × R, g (F p.1) :=
    Fintype.sum_equiv a _ _ (fun _ => rfl)
  rw [e, Fintype.sum_prod_type, Fintype.card_congr a, Fintype.card_prod, Nat.cast_mul]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum, Equiv.sum_comp F g, mul_assoc]

theorem copy_sum {I : Type} [Fintype I] [DecidableEq I]
    (U : I → Type) [∀ i, Fintype (U i)] (i : I)
    (F : Equiv.Perm (U i)) (g : U i → ℚ) :
    (Fintype.card (U i) : ℚ) * (∑ w : ∀ t, U t, g (F (w i))) =
      (Fintype.card (∀ t, U t) : ℚ) * ∑ c, g c :=
  project_sum (Equiv.piSplitAt i U) F g

variable {R : K → Type} [∀ k, Fintype (R k)]
    (a : ∀ k, W ≃ C × R k) (F : K → Equiv.Perm C) (ψ : X ≃ K × C)

def completed (k : K) (w : W) : X := ψ.symm (k, F k (a k w).1)

theorem completed_sum (G : X → ℚ) :
    (Fintype.card C : ℚ) * (∑ k, ∑ w, G (completed a F ψ k w)) =
      (Fintype.card W : ℚ) * ∑ x, G x := by
  have reindex : (∑ p : K × C, G (ψ.symm p)) = ∑ x, G x :=
    Fintype.sum_equiv ψ.symm _ _ (fun _ => rfl)
  rw [← reindex, Fintype.sum_prod_type, mul_sum, mul_sum]
  exact sum_congr rfl fun k _ => project_sum (a k) (F k) (fun c => G (ψ.symm (k,c)))

theorem completed_equal [Nonempty C] (G H : X → ℚ) (same : (∑ x, G x) = ∑ x, H x) :
    (∑ k, ∑ w, G (completed a F ψ k w)) = ∑ k, ∑ w, H (completed a F ψ k w) := by
  apply mul_left_cancel₀ (show (Fintype.card C : ℚ) ≠ 0 from
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [completed_sum, completed_sum, same]

#print axioms project_sum
#print axioms copy_sum
#print axioms completed_sum
#print axioms completed_equal
end
end Uniform2752.Reader.PM
-- Paired import measurement W22.I15.
