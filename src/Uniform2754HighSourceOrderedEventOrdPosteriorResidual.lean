import Uniform2754HighSourceOrderedEventOrdPosteriorCount

/-! The numerator counts actual buckets surviving the past and the next step. The forecast uses the product history only. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} {X : Type} [Fintype X]
    (k : Fin 3) (x : Ticket) (D : BlockData q X)

def residual (g : X → ℚ) (i : ℕ) (z : X) (E : Bucket q → Prop) : ℚ :=
  let V := ET (forecast k x D) g i
  (∑ w, (bucketCount (advance k x D i z E w) : ℚ) * V w) -
    bucketCount E * ∑ w, forecast k x D i z w * V w

theorem residual_iff (g : X → ℚ) (i : ℕ) (z : X) (E : Bucket q → Prop) :
    residual k x D g i z E ≤ 0 ↔
    ∑ w, probability (advance k x D i z E w) * ET (kernelT k x D) g i w ≤
      probability E * ∑ w, kernelT k x D i z w * ET (kernelT k x D) g i w := by
  have hf : forecast k x D = kernelT k x D := by
    funext i z w
    exact forecast_eq _ _ _ _ _ _
  unfold residual
  simp only [hf,sub_nonpos,bucket_mass,div_mul_eq_mul_div,← sum_div]
  exact (div_le_div_iff_of_pos_right (bucket_total_pos q)).symm

#print axioms residual_iff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
