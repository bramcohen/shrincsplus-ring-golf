import Uniform2754IncompletePrefixRawSample
import Uniform2754IncompletePrefixRateTier
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout

def SampleBound (k : Fin 3) (j : Fin 44) (hn : 0 < q) (M : ℕ → ℚ≥0) :=
  ∀ d ≤ q, ∃ A : ℚ,
    avg (fun x : Ticket => avg (fun y => rawSample k j hn x y d)) ≤ A ∧
      A * rateScale k j ^ d ≤ (M d : ℚ)

theorem SampleBound.stored {hn : 0 < q} {M : ℕ → ℚ≥0}
    (h : SampleBound k j hn M) : Stored j k hn M := by
  intro d hd
  obtain ⟨A,le,cap⟩ := h d hd
  rw [stoppedAverage]
  exact (mul_le_mul_of_nonneg_right le (pow_nonneg (scalePositive k j).le d)).trans cap

theorem sampleBoundOfPay {hn : 0 < q} {M : ℕ → ℚ≥0}
    (pay : ℕ → Ticket → Bucket q → ℚ) (A : ℕ → ℚ)
    (cover : ∀ d ≤ q, ∀ x y, rawSample k j hn x y d ≤ pay d x y)
    (raw : ∀ d ≤ q, avg (fun x => avg (pay d x)) ≤ A d)
    (scaled : ∀ d ≤ q, A d * rateScale k j ^ d ≤ (M d : ℚ)) : SampleBound k j hn M := by
  intro d hd
  refine ⟨A d,?_,scaled d hd⟩
  refine le_trans ?_ (raw d hd)
  unfold avg
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  exact div_le_div_of_nonneg_right (sum_le_sum fun y _ => cover d hd x y) (by positivity)

#print axioms SampleBound.stored
#print axioms sampleBoundOfPay
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
