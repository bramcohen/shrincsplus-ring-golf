import Uniform2752ReaderGridTop

/-! A local test for the source marginal of the paired population.
An absent tag can be used for the copies at unusable keys. The payment
inequality is checked separately for each active tag. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Finset
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
set_option exponentiation.threshold 550

variable {A B : Type} [Fintype A] [Fintype B]

theorem cast_sum_le (f : B → ℚ) (s : Finset B) :
    castQ (∑ b ∈ s, f b) ≤ ∑ b ∈ s, castQ (f b) := by
  letI : DecidableEq B := Classical.typeDecidableEq B
  induction s using Finset.induction_on with
  | empty => simp [castQ]
  | @insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb]
    exact (castQ_subadd _ _).trans (add_le_add le_rfl ih)

theorem payment_by_tag (tag : A → Option B) (pay : A → ℚ) (den : ℚ)
    (w : B → ℝ≥0∞) (cost : B → ℝ≥0∞)
    (idle : ∀ i, tag i = none → pay i = 0)
    (active : ∀ b, castQ ((∑ i ∈ univ.filter (fun i => tag i = some b), pay i) / den) ≤
      w b * cost b) :
    castQ ((∑ i, pay i) / den) ≤ ∑ b, w b * cost b := by
  have zero : ∑ i ∈ univ.filter (fun i => tag i = none), pay i = 0 :=
    sum_eq_zero fun i hi => idle i (mem_filter.mp hi).2
  rw [← sum_fiberwise (s := univ) (g := tag), Fintype.sum_option, zero, zero_add, sum_div]
  exact (cast_sum_le (fun b =>
    (∑ i ∈ univ.filter (fun i => tag i = some b), pay i) / den) univ).trans
      (sum_le_sum fun b _ => active b)

variable {Ω : Type} [Fintype Ω]
abbrev PairGrid (Ω : Type) := Ω × Fin (2^128) × Fin (2^128)

theorem payment_grid (tag : PairGrid Ω → Option B) (pay : PairValues Ω)
    (w : B → ℝ≥0∞) (cost : B → ℝ≥0∞)
    (idle : ∀ i, tag i = none → pay i.1 i.2.1 i.2.2 = 0)
    (active : ∀ b, castQ ((∑ i ∈ univ.filter (fun i => tag i = some b), pay i.1 i.2.1 i.2.2) /
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128))) ≤ w b * cost b) :
    castQ (gridMean pay) ≤ ∑ b, w b * cost b := by
  have e := payment_by_tag tag (fun i => pay i.1 i.2.1 i.2.2)
    ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) w cost idle active
  simpa only [Fintype.sum_prod_type, gridMean] using e

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
