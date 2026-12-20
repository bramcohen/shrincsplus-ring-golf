import Uniform2754HighSourceOrderedEventOrdPinResum
import Uniform2754HighSourceOrderedEventOrdPinForced

/-! Charge the excess from singleton branches separately. For each nonempty
set of shared labels, the remaining family sum factors into date sums. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {N n : ℕ} {R : ℕ → Slice} {b : ℕ → ℚ} {raw : Pin → ℝ}
  {weight : Finset Pin → ℝ} {I : Finset (Family N)} {J cap : Family N → ℝ}

def SplitBound (J : Family N → ℝ) (b : ℕ → ℚ) (raw : Pin → ℝ)
    (weight : Finset Pin → ℝ) (I : Finset (Family N)) : Prop :=
  ∀ Y ∈ I, J Y ≤ (∏ p ∈ pinsOf 0 Y, marked b (pinsOf 0 Y) p.1 p.2) *
    ∑ A ∈ (pinsOf 0 Y).powerset, weight A * ∏ p ∈ pinsOf 0 Y \ A, raw p

theorem grouped_bound (hb : ∀ t, 0 ≤ b t) (hr : ∀ p, 0 ≤ raw p)
    (hw : ∀ A, 0 ≤ weight A) (hi : I ⊆ middle R N n)
    (hj : SplitBound J b raw weight I) :
    ∑ Y ∈ I, excess J cap Y ≤
      (∑ Y ∈ I, excess (fun Y => weight ∅ * price b raw Y ∅) cap Y) +
      ∑ A ∈ groups I (pinsOf 0), weight A * forced R b raw N n A := by
  refine excess_majorant (term := fun Y A => weight A * price b raw Y A)
    (price := price b raw) ?_ ?_ (fun A _ => hw A) (fun _ _ _ _ _ => le_rfl)
    (fun A _ => forced_bound R b raw hb hr hi A)
  · intro Y hy
    apply (hj Y hy).trans
    rw [mul_sum]
    exact sum_le_sum fun A _ => le_of_eq (mul_left_comm _ _ _)
  · intro Y _ A _
    apply mul_nonneg (hw A)
    rw [price_dates]
    exact prod_nonneg fun i _ => day_nonneg b raw hb hr _ _ _

theorem residual_bound (hb : ∀ t, 0 ≤ b t) (hr : ∀ p, 0 ≤ raw p)
    (hw : ∀ A, 0 ≤ weight A) (he : weight ∅ = 1) (hi : I ⊆ middle R N n)
    (hj : SplitBound J b raw weight I) (hc : ∀ Y ∈ I, 0 ≤ cap Y) :
    ∑ Y ∈ I, excess J cap Y ≤ forced R b raw N n ∅ - 1 +
      ∑ A ∈ groups I (pinsOf 0), weight A * forced R b raw N n A := by
  apply (grouped_bound (cap := cap) hb hr hw hi hj).trans
  refine add_le_add_left (le_trans (sum_le_sum ?_) (solo_bound R b raw hb hr hi)) _
  intro Y hy
  simp only [excess,he,one_mul]
  refine max_le (sub_le_self _ (hc Y hy)) ?_
  rw [price_dates]
  exact prod_nonneg fun i _ => day_nonneg b raw hb hr _ _ _

#print axioms residual_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
