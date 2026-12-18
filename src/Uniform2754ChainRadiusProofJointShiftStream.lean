import Uniform2754ChainWarmProofTraceFrame
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Intake (Occupancy)
open WarmCore.Intake
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 65536

namespace LeanBridge

theorem paidAt (D : Books) (u q e t : ℕ) (hu : Width u) (hq : q≤28)
    (ok : (List.range 6).all (binding D u q e t).test = true) (j : ℕ) (hj : j ≤ 6) :
    let z := binding D u q e t
    let S := Fast.run (quoteTable D) u q (2^192) (Inverse.choose (slim D u q e t)) j
    (∀ s ∈ S.retained,S.fineWeight s ≤ weight (z.state j) s) ∧
    (∀ k ≤ q,S.fallbackWeight k ≤ z.old j k) := by
  intro z S
  unfold z
  rw [old _ _ _ _ _ _ hu hj,state _ _ _ _ _ _ hu hj]
  refine allRows D u q e t hu hq ?_ j hj
  intro n hn
  have h := List.all_eq_true.mp ok n (List.mem_range.mpr hn)
  simp only [Light.Setup.test,stage D u q e t n hn,state D u q e t n hu (by omega)] at h
  rw [show (binding D u q e t).u=u by rfl,age u n hu hn] at h
  exact h



def replayAt (D : Books) (u q e t j : ℕ) : SumAt Row :=
  let z := binding D u q e t
  rowMass (allMarked q) (weight (z.state j)) (2^192) + wild q (2^192) (z.old j)

theorem replayUpper (D : Books) (u q e t : ℕ) (hu : Width u) (hq : q≤28)
    (ok : (List.range 6).all (binding D u q e t).test = true) (j : ℕ) (hj : j ≤ 6) :
    let S := Fast.run (quoteTable D) u q (2^192) (Inverse.choose (slim D u q e t)) j
    Below q (S.read q (2^192) (2^192)) (replayAt D u q e t j) := by
  intro S f pos
  obtain ⟨fine,coarse⟩ := paidAt D u q e t hu hq ok j hj
  have vs : S.valid q := Fast.valid _ _ _ _ _ _
  let z := binding D u q e t
  simp only [Machine.State.read,replayAt,Pi.add_apply,rowMass,wild]
  apply add_le_add
  · refine le_trans (b:=∑ s ∈ S.retained,(weight (z.state j) s:ℚ)/(↑((2:ℕ)^192):ℚ) * f (.inl s)) ?_ ?_
    · exact sum_le_sum fun s h => mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (fine s h)) (by positivity)) (pos _ (vs s h))
    refine sum_le_sum_of_subset_of_nonneg (fun s h => (memUniverse s q).mpr (vs s h)) ?_
    exact fun s h _ => mul_nonneg (by positivity) (pos (.inl s) ((memUniverse s q).mp h))
  refine sum_le_sum fun k h => ?_
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (coarse k (by simpa using h))) (by positivity))
    (pos (.inr k) trivial)
#print axioms replayUpper
end LeanBridge
end Inverse
end Direct
end RoundedRates
end Forward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
