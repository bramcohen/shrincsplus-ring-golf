import RetainLanePrice2752
import RetainLanesProof2752
import RetainTerminalProof2752
import RetainFeeKey2752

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

open Reentry.Partial Reentry.Partial.Flex
open PhysicalSum.ChainRim.Duty.LatePair.Joint
namespace Terminal
open Sweep

def tariff (q : ℕ) : RetainPacked2752.Tariff :=
  fun d m r b s p y h D => priceKey gridUnit q d (LightMaskList.maskOf m) r b s p y h D

theorem lanePrice_eq (q : ℕ) :
    RetainPacked2752.lanePrice q (tariff q) = cells q := by
  funext d x s m r
  let w := restore x
  change RetainPacked2752.lanePrice q (tariff q) d (packedState w) s m r =
    endCells gridUnit q d w s (LightMaskList.maskOf m) r
  simp only [RetainPacked2752.lanePrice, packedAdd, cold_eq, hot_eq, quiet_eq, endCells,
    chosenPriceKey, tariff, feeAge, Bool.false_eq_true, if_false, if_true]
  <;> rfl

theorem pricedBudget (D : Books) (S : Thresholds) (t : Fin 28) (ht : 2 < t.val+1)
    (M : Fin 3 → ℕ) (ticks : ℕ)
    (bound : ∀ i, RetainPacked2752.priced (config D i (t.val+1) (S i t).1 (S i t).2)
        (tariff (t.val+1)) ≤ M i)
    (check : (∑ i, widthTotal t i (M i)) * 10^9 ≤
        ticks * (widthDen * walkUnit (t.val+1))) :
    (∑ p ∈ range 8, subtotal D S t p) ≤ (ticks : ℚ) / 10^9 := by
  refine totalBudget D S t ht M ticks (fun i => ?_) check
  rw [← lanePrice_eq]
  exact bound i

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
