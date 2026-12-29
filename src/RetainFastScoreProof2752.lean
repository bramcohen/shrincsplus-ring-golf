import RetainFastScore2752
import RetainMergedProof2752
import RetainTablesProof2752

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
open RetainPacked2752 (fastScore fastPrice fastPlan)

theorem fastSound (D : Books) (i : Fin 3) (q e t : ℕ) (hq : q ≤ 28) :
    Sweep.Sound D i q e t observe (fastPlan (config D i q e t)) := by
  refine ⟨fun _ _ _ => rfl, fun b _ _ => unit_pos i q b.val, ?_⟩
  intro b _ hi F
  let u := Event.width i
  have hu : u ≤ 64 := by unfold u; fin_cases i <;> decide +kernel
  let W := prescribed D u q e t
  let xs := RetainBatch2752.replay (fastPlan (config D i q e t)) b.val
  change RetainBatch2752.value (observe (ordinaryStep u b.val q F)) xs +
    ingress D i q e t b F ≤ RetainBatch2752.value (RetainPacked2752.priceAt (Sweep.packedPrice F))
      (RetainPacked2752.merged u b.val q xs
        (RetainPacked2752.youngList u b.val q (fun w => W (b.val-1) (markAt w))))
  rw [merged_eq u b.val q (Sweep.packedPrice F) hu (by omega) hq,
      ordinary_eq, youngList_eq u b.val q (W (b.val-1))]
  exact le_of_eq (congrArg (RetainBatch2752.value (observe (ordinaryStep u b.val q F)) xs + ·)
    (supply_eq D i q e t b F).symm)

theorem fastPrice_eq (D : Books) (i : Fin 3) (q e t : ℕ) :
    fastPrice (config D i q e t) sixRows (tables q) = fullPrice i q := by
  change RetainPacked2752.lastPrice (Event.width i) q
    (RetainPacked2752.lanePrice q (RetainPacked2752.priceTables q sixRows (tables q))) = _
  rw [priceTables_eq, lanePrice_eq, lastPrice_eq]

theorem fastBudget (D : Books) (S : Thresholds) (t : Fin 28) (ht : 2 < t.val+1)
    (M : Fin 3 → ℕ) (ticks : ℕ)
    (bound : ∀ i, fastScore (config D i (t.val+1) (S i t).1 (S i t).2)
        sixRows (tables (t.val+1)) ≤ M i)
    (check : (∑ i, widthTotal t i (M i)) * 10^9 ≤
        ticks * (widthDen * walkUnit (t.val+1))) :
    (∑ p ∈ range 8, subtotal D S t p) ≤ (ticks : ℚ) / 10^9 := by
  refine Sweep.budget D S t ht observe
    (fun i => fastPlan (config D i (t.val+1) (S i t).1 (S i t).2)) M ticks
    (fun i => fastSound D i _ _ _ (by omega)) ?_ ?_ check
  · intro i
    have h := bound i
    simp only [fastScore, fastPrice_eq, initial_eq] at h
    exact h
  · unfold walkUnit rowUnit gridUnit
    positivity

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
