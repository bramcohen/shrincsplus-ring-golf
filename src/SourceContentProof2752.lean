import SourceRowContent2752
import SourceWalkSparse2752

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
open Bulk.Capped (grid)
namespace FixedUnit
open Sweep
open RetainBatch2752 (value)
open RetainPacked2752.Content
open RetainPacked2752 (priceAt youngList)
open RetainPacked2752.Products (multiplier)
open PhysicalSum.ChainRim.Duty.LatePair.Joint

/-! SourceLean2752.md, Removing common content in the exact Walk rows. -/

theorem row_dot (u b q : ℕ) (F : RetainPacked2752.Price) (hb : b ≤ 7) (hq : q ≤ 28)
    (a : RetainPacked2752.Row) (V : RetainBatch2752.Vec) :
    value (priceAt F) (emitContent u b q a V) =
      RetainBatch2752.dot (vectorPrice u b q F a) V (a.n+1) := by
  unfold emitContent
  rw [RetainPacked2752.cachedVec_eq]
  split
  · exact vectorValue u b q F hb hq a V
  · rw [RetainBatch2752.scale_eq,vectorValue u b q F hb hq]
    exact dot_scaled _ V _ _ (divides V _)

theorem merged_value (u b q : ℕ) (F : RetainPacked2752.Price) (hb : b ≤ 7) (hq : q ≤ 28)
    (xs : RetainBatch2752.Batch RetainPacked2752.Output)
    (ys : RetainBatch2752.Batch RetainPacked2752.Entry) :
    value (priceAt F) (mergedContent u b q xs ys) =
      value (priceAt F) (RetainPacked2752.merged u b q xs ys) := by
  rw [mergedContent,RetainPacked2752.merged,RetainBatch2752.append_eq,
    RetainBatch2752.append_eq,render_eq u b q F hb hq]
  refine congrArg₂ Nat.add ?_ rfl
  exact RetainBatch2752.bundle_eq _ _ _ _ _ _ _ (row_dot u b q F hb hq)

theorem content_mass (i : Fin 3) (q e t : ℕ) (hq : q ≤ 28)
    (b : ℕ) (hi : b ≤ 7) (F : Paired.Duty.Numeric.Kernel) :
    value (observe F) (runContent (config grid i q e t) b) = mass i q e t b F := by
  induction b generalizing F with
  | zero => rfl
  | succ b ih =>
    by_cases z : b = 0
    · subst b
      rfl
    let j : Fin 11 := ⟨b,by omega⟩
    let u := Event.width i
    have hu : u ≤ 64 := by unfold u; fin_cases i <;> decide +kernel
    let W := prescribed grid u q e t
    let xs := runContent (config grid i q e t) b
    let c := multiplier u q b
    rw [runContent,if_neg z,RetainBatch2752.radix_eq,mass,
      dif_pos (show 1 ≤ b ∧ b ≤ 6 by omega)]
    change value (priceAt (packedPrice F))
      (mergedContent u b q xs (RetainBatch2752.scale c
        (youngList u b q (fun w => W (b-1) (markAt w))))) = _
    rw [merged_value u b q (packedPrice F) (by omega) hq,
        merged_scaled c u b q (packedPrice F) hu (by omega) hq,ordinary_eq,
        youngList_eq u b q (W (b-1))]
    refine congrArg₂ Nat.add (ih (by omega) (ordinaryStep u b q F)) ?_
    exact congrArg₂ Nat.mul (multiplier_eq i q b) (supply_eq grid i q e t j F)

open Sources.WalkDots (factored_eq)
open Terminal (sixRows tables fastPrice_eq)

theorem content_score (S : Thresholds) (l : Fin 28) (i : Fin 3) :
    scoreContent (setup S l i) sixRows (tables (l.val+1)) =
      total i (l.val+1) (S i l).1 (S i l).2 := by
  let q := l.val+1
  let s := config grid i q (S i l).1 (S i l).2
  rw [scoreContent,factored_eq]
  change multiplier (Event.width i) q 7 *
      RetainPacked2752.initial s (RetainPacked2752.fastPrice s sixRows (tables q) true) +
    value (priceAt (RetainPacked2752.fastPrice s sixRows (tables q) false)) (runContent s 7) = _
  unfold s
  rw [fastPrice_eq,initial_eq,multiplier_eq,total]
  refine congrArg₂ Nat.add rfl ?_
  exact content_mass i q (S i l).1 (S i l).2 (by unfold q; omega) 7 (by decide)
    (terminal gridUnit i q false)

#print axioms row_dot
#print axioms merged_value
#print axioms content_mass
#print axioms content_score
end FixedUnit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
