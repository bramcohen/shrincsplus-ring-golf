import Uniform2752ReaderTagBlock

/-! ReaderTagLaw2752 §§1–2. Recover the mass of a fixed prefix
and the uniform complement from the individual fibre equalities.
This is a sum over all decorations, with multiplicities retained. -/
namespace Uniform2752.Reader.Prep.Block
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {Y C R : Type} [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]
    (b : Block Y) (split : Y ≃ C × R)

theorem joint (v : C) (r : R) :
    (∑ z, if split (b.value z) = (v,r) then b.wt z else 0) =
      1 / (Fintype.card C : ℚ) * (1 / (Fintype.card R : ℚ)) := by
  simp only [← Equiv.eq_symm_apply,b.fibre]
  rw [Fintype.card_congr split,Fintype.card_prod,Nat.cast_mul,div_mul_div_comm,one_mul]

theorem cylinder [Nonempty R] (v : C) :
    (∑ z, if (split (b.value z)).1 = v then b.wt z else 0) =
      1 / (Fintype.card C : ℚ) := by
  have e (z : b.Z) :
      (if (split (b.value z)).1 = v then b.wt z else 0) =
      ∑ r, if split (b.value z) = (v,r) then b.wt z else 0 := by
    generalize split (b.value z) = p
    obtain ⟨x,y⟩ := p
    by_cases h : x = v <;> simp [h]
  simp_rw [e]
  rw [sum_comm]
  simp_rw [joint b split v]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]
  have nz : (Fintype.card R : ℚ) ≠ 0 := by positivity
  rw [one_div,one_div,mul_inv_cancel₀ nz,mul_one]

end
end Uniform2752.Reader.Prep.Block
