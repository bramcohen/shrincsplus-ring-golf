import Uniform2754CompleteCylinderDegree
import Uniform2754CompleteCylinderEvaluate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.CarrierEncode
open Rolling
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

/-- Collect the active lanes by their exact owner set before summing
the marker expansion. Each degree uses the same rolling table. -/
theorem cylinderCollect (M : Finset (Fin n)) (level : Fin n → ℕ) (l : ℕ)
    (T : Rolling.Table) :
    (∑ a ∈ states n, cylinderFee M level l a * T (census a)) =
      Projected.contraction n 0 (2^l) (fun i => degreeRate i T) +
      ∑ J ∈ Projected.marked M, Projected.weight level J *
        Projected.contraction n J.card (2^l) (fun i => degreeRate i T) := by
  have maps (a) (_ : a ∈ states n) : activeSet a ∈ (univ : Finset (Fin n)).powerset :=
    mem_powerset.mpr (subset_univ _)
  have eq := Projected.collect univ M (subset_univ _) (2^l)
    (fun i => degreeRate i T) (Projected.weight level)
  rw [card_univ,Fintype.card_fin] at eq
  rw [← sum_fiberwise_of_maps_to maps,← eq]
  refine sum_congr rfl fun A _ => ?_
  rw [← activeDegree A T,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc, mul_sum, sum_div]
  refine sum_congr rfl fun a ha => ?_
  change Projected.markedFactor M (activeSet a) level /
    ((2 : ℚ)^l)^(activeSet a).card * T (census a) = _
  rw [(mem_filter.mp ha).2,div_mul_eq_mul_div]
  rfl

#print axioms cylinderCollect
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
