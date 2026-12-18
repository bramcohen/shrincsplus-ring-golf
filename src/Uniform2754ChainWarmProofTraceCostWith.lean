import Uniform2754ChainWarmProofTraceBasis
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Send

namespace Shared
theorem paymentNN (q : ℕ) (d : Fin 4) (B : WarmCore.Cube) (x : Label) (i : Index)
    (e : Ticket) (m v : Mask) : 0 ≤ payment q d B x i e m v := by
  unfold payment
  split
  · rw [Sleep.totalEq]
    have hn := Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator_pos 0
    unfold Sleep.divisor Sleep.denom
    positivity
  exact le_rfl

theorem collectNN (q k : ℕ) (d : Fin 4) (B : WarmCore.Cube) (s : Marked)
    {f : Eval} (h : ∀ e m v,0 ≤ f e m v) :
    0 ≤ Send.collect q k d (Send.midPrice B) s f := by
  simp only [Send.collect,purchase,shift]
  apply sum_nonneg
  intro m _
  apply sum_nonneg
  intro x _
  refine mul_nonneg (by positivity) ?_
  split
  · apply sum_nonneg
    intro j _
    apply mul_nonneg
    · unfold Send.midPrice
      positivity
    apply sum_nonneg
    intro v _
    apply sum_nonneg
    intro z _
    refine mul_nonneg (by positivity) ?_
    split
    · apply h
    exact le_rfl
  exact le_rfl

end Shared
end Forward.RoundedRates.Send

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Shared
variable {i : Fin 28}

theorem evalNN (T : Frames i) (d : Fin 4) {f : Send.Shared.Eval}
    (h : ∀ e m v,0 ≤ f e m v) : 0 ≤ evaluate T d f := by
  apply sum_nonneg
  intro s _
  apply mul_nonneg
  · unfold keptMass
    apply sum_nonneg
    intro a _
    have := RoundedRates.weightNN i a
    positivity
  apply collectNN
  exact h

def costWith (T : Frames i) (d : Fin 4) (A : Send.Shared.Label → Send.Shared.Index → ℚ) :=
  ∑ x ∈ Send.Shared.labels (i.val+1), ∑ j ∈ Send.Shared.cells (i.val+1),
    A x j * evaluate T d (Send.Shared.payment (i.val+1) d WarmCore.Cube16B8.data x j)

theorem costWithBound (T : Frames i) (d : Fin 4) (A : Send.Shared.Label → Send.Shared.Index → ℚ)
    (ha : ∀ x ∈ Send.Shared.labels (i.val+1),∀ j ∈ Send.Shared.cells (i.val+1),Send.Shared.price (i.val+1) d x j ≤ A x j) :
    jointCost T d ≤ costWith T d A := by
  rw [compressedEq]
  apply sum_le_sum
  intro x hx
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_right (ha x hx j hj)
  exact evalNN T d (Send.Shared.paymentNN _ _ _ _ _)

#print axioms costWithBound
