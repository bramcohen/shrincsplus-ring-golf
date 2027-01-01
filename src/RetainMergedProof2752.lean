import RetainMerged2752
import RetainColumnsProof2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

namespace Sweep
open RetainBatch2752 (append_eq expand_eq)
open RetainPacked2752 (regularGood regularRest regularColumns freshColumns
  regularList ordinaryPrice freshPrice youngList merged)

theorem regular_value (u b q : ℕ) (F : RetainPacked2752.Price) (hu : u ≤ 64)
    (hb : b ≤ 7) (hq : q ≤ 28) (x : RetainPacked2752.Output) :
    RetainBatch2752.value (perColumn u b q F) (regularGood u b q x) +
    RetainBatch2752.value (RetainPacked2752.priceAt F) (regularRest u b q x) = ordinaryPrice u b q F x := by
  by_cases hg : RetainPacked2752.inRange q x = true
  · have validX : valid (restore x.2) q := by
      rw [RetainPacked2752.inRange, decide_eq_true_eq] at hg
      exact hg
    have hm : ∀ r, RetainPacked2752.incoming u b q x.2 r ≤ 2^590 := by
      change ∀ r, RetainPacked2752.incoming u b q (packedState (restore x.2)) r ≤ 2^590
      rw [packedIncoming]
      exact small q u b (restore x.2) hq hu validX
    simp only [regularGood, regularRest, if_pos hg, RetainBatch2752.value, add_zero, regularColumns]
    exact columns_eq u b q F x.2 x.1 true _ hb hq hm
  · simp only [regularGood, regularRest, if_neg hg, RetainBatch2752.value, zero_add, regularList,
      RetainPacked2752.concat_eq, RetainPacked2752.emitCost_eq]
    <;> rfl

theorem merged_eq (u b q : ℕ) (F : RetainPacked2752.Price) (hu : u ≤ 64)
    (hb : b ≤ 7) (hq : q ≤ 28) (xs : RetainBatch2752.Batch RetainPacked2752.Output)
    (W : RetainPacked2752.State → ℕ) :
    RetainBatch2752.value (RetainPacked2752.priceAt F) (merged u b q xs (youngList u b q W)) =
      RetainBatch2752.value (ordinaryPrice u b q F) xs + RetainBatch2752.value (freshPrice u b q F) (youngList u b q W) := by
  rw [merged, append_eq, render_eq u b q F hb hq, append_eq, expand_eq, expand_eq,
    expand_eq, add_right_comm]
  refine congrArg₂ Nat.add
    (RetainPacked2752.add_value _ _ _ xs (regular_value u b q F hu hb hq)) ?_
  apply RetainPacked2752.same_value
  intro x hx
  exact columns_eq u b q F x.1.w false false x.1.digits hb hq
    (RetainPacked2752.member_young u b q W x hx hq)

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
