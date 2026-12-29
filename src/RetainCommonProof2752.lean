import RetainCommon2752
import RetainFastScoreProof2752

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
open RetainBatch2752 (value append_eq expand_eq)
open RetainPacked2752 (inRange regularGood regularRest regularColumns freshColumns
  regularList ordinaryPrice freshPrice youngList merged)
open RetainPacked2752.Products (multiplier common inject)
open Reentry.Partial Reentry.Partial.Flex
open PhysicalSum.ChainRim.Duty.LatePair.Joint

theorem merged_scaled (c : ℕ) (u b q : ℕ) (F : RetainPacked2752.Price) (hu : u ≤ 64)
    (hb : b ≤ 7) (hq : q ≤ 28) (xs : RetainBatch2752.Batch RetainPacked2752.Output)
    (W : RetainPacked2752.State → ℕ) :
    RetainBatch2752.value (RetainPacked2752.priceAt F) (RetainPacked2752.merged u b q xs (RetainBatch2752.scale c (youngList u b q W))) =
      RetainBatch2752.value (ordinaryPrice u b q F) xs + c * RetainBatch2752.value (freshPrice u b q F) (youngList u b q W) := by
  rw [RetainPacked2752.merged, RetainBatch2752.append_eq, render_eq u b q F hb hq, RetainBatch2752.append_eq, RetainBatch2752.expand_eq, RetainBatch2752.expand_eq,
    RetainBatch2752.expand_eq, RetainBatch2752.scale_eq, add_right_comm]
  refine congrArg₂ Nat.add
    (RetainPacked2752.add_value _ _ _ xs (regular_value u b q F hu hb hq)) ?_
  apply congrArg (c * ·)
  apply RetainPacked2752.same_value
  intro x hx
  exact columns_eq u b q F x.1.w false false x.1.digits hb hq
    (RetainPacked2752.member_young u b q W x hx hq)

def exactMass (D : Books) (i : Fin 3) (q e t : ℕ) : Populations :=
  fun b F => RetainBatch2752.value (observe F) (RetainPacked2752.Products.common (config D i q e t) b)

theorem exactStep (D : Books) (i : Fin 3) (q e t : ℕ) (hq : q ≤ 28)
    (b : Fin 11) (lo : 1 ≤ b.val) (hi : b.val ≤ 6) (F : Cont) :
    exactMass D i q e t (b.val+1) F =
      exactMass D i q e t b.val (ordinaryStep (Event.width i) b.val q F) +
      RetainPacked2752.Products.multiplier (Event.width i) q b.val * ingress D i q e t b F := by
  let u := Event.width i
  have hu : u ≤ 64 := by unfold u; fin_cases i <;> decide +kernel
  let W := prescribed D u q e t
  let xs := RetainPacked2752.Products.common (config D i q e t) b.val
  let c := RetainPacked2752.Products.multiplier u q b.val
  rw [exactMass, RetainPacked2752.Products.common, if_neg (show b.val ≠ 0 by omega), RetainBatch2752.radix_eq,
      RetainPacked2752.Products.inject, RetainPacked2752.cachedMerged_eq]
  change RetainBatch2752.value (RetainPacked2752.priceAt (Sweep.packedPrice F))
    (RetainPacked2752.merged u b.val q xs (RetainBatch2752.scale c
      (youngList u b.val q (fun w => W (b.val-1) (markAt w))))) = _
  rw [merged_scaled c u b.val q (Sweep.packedPrice F) hu (by omega) hq, ordinary_eq,
      youngList_eq u b.val q (W (b.val-1))]
  exact congrArg (fun a => RetainBatch2752.value (observe (ordinaryStep u b.val q F)) xs + c * a)
    (supply_eq D i q e t b F)

theorem multiplier_pos (i : Fin 3) (q b : ℕ) : 0 < RetainPacked2752.Products.multiplier (Event.width i) q b := by
  induction b with
  | zero => exact Nat.one_pos
  | succ b ih =>
    rw [RetainPacked2752.Products.multiplier]
    split
    · exact Nat.one_pos
    · exact Nat.mul_pos ih (unit_pos i q b)

def exactTable (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) : Table :=
  fun b F => (exactMass D i q e t b F : ℚ) /
    ((RetainPacked2752.Products.multiplier (Event.width i) q b * populationUnit R i q b : ℕ) : ℚ)

theorem constantUnit (R : ℕ) (i : Fin 3) (q b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 6) :
    RetainPacked2752.Products.multiplier (Event.width i) q (b+1) * populationUnit R i q (b+1) =
      RetainPacked2752.Products.multiplier (Event.width i) q b * populationUnit R i q b := by
  rw [RetainPacked2752.Products.multiplier, if_neg (show b ≠ 0 by omega), populationUnit_step R i q b hi, Nat.mul_assoc]
  <;> rfl

theorem exactForward (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (hq : q ≤ 28) :
    ForwardBound D R i q e t (exactTable D R i q e t) := by
  constructor
  · intro F
    unfold exactTable
    positivity
  · intro b lo hi F
    rw [startStep_eq _ _ _ _ _ _ _ hi]
    unfold exactTable
    rw [constantUnit R i q b.val lo hi, exactStep D i q e t hq b lo hi F,
      Nat.cast_add, Nat.cast_mul, Nat.cast_mul, add_div]
    have hp : (RetainPacked2752.Products.multiplier (Event.width i) q b.val : ℚ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (multiplier_pos i q b.val))
    rw [mul_div_mul_left _ _ hp]

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
