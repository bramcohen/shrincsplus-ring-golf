import RetainTerminal2752
import RetainMaskWeightProof2752
import RetainPlanProof2752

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
open RetainPacked2752 (lastWeight lastMask lastRow lastPrice dueWord pop)

def cells (q : ℕ) : RetainPacked2752.Cells :=
  fun d w s m r => endCells gridUnit q d (restore w) s (LightMaskList.maskOf m) r

theorem lastWeight_eq (u q : ℕ) (w : Window) (j : ℕ) :
    lastWeight u q (packedState w) j = rowWeight q u w j := by
  rw [lastWeight, packedIncoming]
  rfl

theorem lastRow_eq (i : Fin 3) (q : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :
    lastRow (Event.width i) q (cells q) d inc fst (packedState w) E L =
      endRow gridUnit i q d inc fst w E L := by
  simp only [lastRow, packedAdd, endRow, endMask, addRange_eq, applyWindow_eq]
  refine sum_congr rfl fun s _ => sum_congr rfl fun m hm => ?_
  have h : d ∈ LightMaskList.maskOf m ↔ m.testBit d.val = true := by
    simp [LightMaskList.maskOf]
  have hw := weight_eq (Event.width i) q w.k E L s inc d ⟨m,mem_range.mp hm⟩
  have hc := card_eq inc d ⟨m,mem_range.mp hm⟩
  simp only [lastMask, packedState, hw, hc, h, Finset.card_pos]
  <;> rfl

theorem lastPrice_eq (i : Fin 3) (q : ℕ) :
    lastPrice (Event.width i) q (cells q) = fullPrice i q := by
  funext fst inc seen x
  let w := restore x
  change lastPrice (Event.width i) q (cells q) fst inc seen (packedState w) =
    terminal gridUnit i q fst inc seen w
  rw [← evalEnd_eq]
  simp only [lastPrice, packedAdd, lastWeight_eq, RetainPacked2752.tags,
    lastRow_eq, evalEnd, evalTags]
  <;> rfl

theorem totalBudget (D : Books) (S : Thresholds) (t : Fin 28) (ht : 2 < t.val+1)
    (M : Fin 3 → ℕ) (ticks : ℕ)
    (bound : ∀ i, RetainPacked2752.total (config D i (t.val+1) (S i t).1 (S i t).2)
        (cells (t.val+1)) ≤ M i)
    (check : (∑ i, widthTotal t i (M i)) * 10^9 ≤
        ticks * (widthDen * walkUnit (t.val+1))) :
    (∑ p ∈ range 8, subtotal D S t p) ≤ (ticks : ℚ) / 10^9 := by
  refine planBudget D S t ht M ticks (fun i => ?_) check
  rw [← lastPrice_eq]
  exact bound i

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
