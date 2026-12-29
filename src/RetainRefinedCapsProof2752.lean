import RetainFastScoreProof2752
import RetainRefinedCaps2752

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
open RetainRefinedCaps2752 (widthTicks)

def target (t : Fin 28) (i : Fin 3) :=
  widthTicks (t.val+1) i * (widthDen * walkUnit (t.val+1)) /
    (10^9 * (widthAtom i * Load.pooled i.val (t.val+1)))

def refinedCap (t : Fin 28) : ℚ :=
  (RetainRefinedCaps2752.ticks (t.val+1) : ℚ) / 10^9

theorem targetRoom (t : Fin 28) (i : Fin 3) :
    widthTotal t i (target t i) * 10^9 ≤
      widthTicks (t.val+1) i * (widthDen * walkUnit (t.val+1)) := by
  unfold widthTotal
  rw [mul_comm, ← mul_assoc, mul_comm _ (target t i)]
  exact Nat.div_mul_le_self _ _

theorem totalRoom (t : Fin 28) (ht : 6 ≤ t.val+1) :
    (∑ i, widthTotal t i (target t i)) * 10^9 ≤
      RetainRefinedCaps2752.ticks (t.val+1) * (widthDen * walkUnit (t.val+1)) := by
  rw [sum_mul]
  refine le_trans (sum_le_sum (fun i _ => targetRoom t i)) ?_
  rw [← sum_mul, Fin.sum_univ_three, RetainRefinedCaps2752.ticks, if_neg (by omega)]

theorem refinedSum : (∑ t : Fin 28, refinedCap t) = 114847216979 / 10^9 := by
  decide +kernel

theorem refinedSubtotal (D : Books) (S : Thresholds) (t : Fin 28) (ht : 6 ≤ t.val+1)
    (bound : ∀ i, RetainPacked2752.fastScore (config D i (t.val+1) (S i t).1 (S i t).2)
        sixRows (tables (t.val+1)) ≤ target t i) :
    (∑ p ∈ range 8, subtotal D S t p) ≤ refinedCap t :=
  fastBudget D S t (by omega) (target t) _ bound (totalRoom t ht)

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
