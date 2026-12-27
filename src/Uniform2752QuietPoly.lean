import Uniform2752QuietType
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the distribution of the number of side slots as polynomial coefficients.
Statement first. `onesOf τ` is the number of slots of type 1 (side offset). `typePoly a p = C (typeW a p 0) + C (typeW a p 1) * X + C (typeW a p 2)`.
`typePoly_expand`: `∏ h, typePoly (a h) (p h) = ∑ τ, C (∏ h, typeW (a h) (p h) (τ h)) * X ^ onesOf τ`.
`poly_sum`: for every `g : ℕ → ℚ`, `∑ τ, (∏ h, typeW (a h) (p h) (τ h)) * g (onesOf τ) = ∑ j ∈ range (card H + 1), g j * (∏ h, typePoly (a h) (p h)).coeff j`.
So the weight of exactly `j` side slots is the coefficient of `X ^ j` in the product of the per-slot polynomials (a Poisson-binomial law).
The hypotheses are jointly satisfiable (for example `H` empty). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section

variable {H : Type} [Fintype H] [DecidableEq H]

def onesOf (τ : H → Fin 3) : ℕ := (univ.filter fun h => τ h = 1).card

def typePoly (a p : ℚ) : ℚ[X] := Polynomial.C (typeW a p 0) + Polynomial.C (typeW a p 1) * Polynomial.X + Polynomial.C (typeW a p 2)

theorem typePoly_expand (a p : H → ℚ) :
    ∏ h, typePoly (a h) (p h) =
      ∑ τ : H → Fin 3, Polynomial.C (∏ h, typeW (a h) (p h) (τ h)) * Polynomial.X ^ onesOf τ := by
  have e : ∀ h, typePoly (a h) (p h) =
      ∑ i : Fin 3, Polynomial.C (typeW (a h) (p h) i) * Polynomial.X ^ (if i = 1 then 1 else 0) := by
    intro h
    simp [typePoly, Fin.sum_univ_three]
  rw [prod_congr rfl (fun h _ => e h),
    Finset.prod_univ_sum (fun _ : H => (univ : Finset (Fin 3)))
      (fun h i => Polynomial.C (typeW (a h) (p h) i) * Polynomial.X ^ (if i = 1 then 1 else 0)), Fintype.piFinset_univ]
  refine sum_congr rfl fun τ _ => ?_
  rw [prod_mul_distrib, ← map_prod Polynomial.C, Finset.prod_pow_eq_pow_sum, onesOf, Finset.card_filter]

theorem poly_sum (a p : H → ℚ) (g : ℕ → ℚ) :
    ∑ τ : H → Fin 3, (∏ h, typeW (a h) (p h) (τ h)) * g (onesOf τ) =
      ∑ j ∈ range (Fintype.card H + 1), g j * (∏ h, typePoly (a h) (p h)).coeff j := by
  rw [typePoly_expand, finset_sum_coeff]
  simp_rw [coeff_C_mul_X_pow, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  have hlt : onesOf τ < Fintype.card H + 1 := by
    unfold onesOf
    exact Nat.lt_succ_of_le (card_le_univ _)
  rw [sum_eq_single (onesOf τ)]
  · simp [mul_comm]
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (mem_range.mpr hlt) h

#print axioms typePoly_expand
#print axioms poly_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry
