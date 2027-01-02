import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The constant-score construction of ReaderScalarGrid2752.
The fee may be signed. The source uses its positive-part cast. -/
set_option autoImplicit false
namespace Uniform2752.Reader.Scalar
open Finset
open scoped Classical

private theorem card {m n : ℕ} (U : Fin n → Prop) (f : {i // ¬U i} ≃ Fin m) :
    Fintype.card {i // ¬U i} = m :=
  (Fintype.card_congr f).trans (Fintype.card_fin m)

theorem population (e : ℚ) (lo : 0 ≤ e) (hi : e ≤ 1) :
    ∃ (t : ℕ) (_ : 0 < t) (U : Fin t → Prop),
      (Fintype.card {i // ¬U i} : ℚ) = e * t := by
  let m := e.num.natAbs
  have eq : (m : ℚ) = e * e.den := by
    have h : 0 ≤ e.num := Rat.num_nonneg.mpr lo
    unfold m
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg h]
    exact (div_eq_iff (by exact_mod_cast e.den_ne_zero)).mp (Rat.num_div_den e)
  have le : m ≤ e.den := by
    have l := eq.trans_le (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _))
    rw [one_mul] at l
    exact_mod_cast l
  let U : Fin e.den → Prop := fun i => m ≤ i.val
  refine ⟨e.den, e.den_pos, U, ?_⟩
  let f : {i // ¬U i} ≃ Fin m :=
    ⟨fun i => ⟨i.val.val, Nat.lt_of_not_ge i.property⟩,
      fun j => ⟨⟨j.val, j.isLt.trans_le le⟩, Nat.not_le_of_lt j.isLt⟩,
      fun _ => rfl, fun _ => rfl⟩
  refine Eq.trans (congrArg (Nat.cast : ℕ → ℚ) ?_) eq
  exact card U f

variable {Ω : Type} [Fintype Ω]

theorem total (N : ℕ) (x : ℚ) :
    (∑ _ : Ω, ∑ _ : Fin N, ∑ _ : Fin N, x) =
      (Fintype.card Ω : ℚ) * (N * (N : ℚ)) * x := by
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem mean [Nonempty Ω] {N : ℕ} (h : 0 < N) (x : ℚ) :
    (∑ _ : Ω, ∑ _ : Fin N, ∑ _ : Fin N, x) /
      ((Fintype.card Ω : ℚ) * (N * (N : ℚ))) = x := by
  rw [total, mul_comm _ x, mul_div_cancel_right₀ _ (by positivity)]

theorem path (N : ℕ) (e x a b : ℚ) (U : Ω → Prop)
    (count : (Fintype.card {i // ¬U i} : ℚ) = e * Fintype.card Ω) :
    (∑ _ : Ω, ∑ _ : Fin N, ∑ _ : Fin N, x) ≤
      (Fintype.card {i // ¬U i} : ℚ) * (N * (N : ℚ)) +
      (∑ _ : Ω, ∑ _ : Fin N, ∑ _ : Fin N, (x - e - (a + b))) +
      (Fintype.card Ω : ℚ) * (N * (N : ℚ)) * a +
      (Fintype.card Ω : ℚ) * (N * (N : ℚ)) * b := by
  rw [total, total, count]
  exact le_of_eq (by ring)

#print axioms population
#print axioms mean
#print axioms path
end Uniform2752.Reader.Scalar
