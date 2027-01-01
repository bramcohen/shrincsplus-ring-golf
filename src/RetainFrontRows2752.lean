import RetainFrontAligned2752
import RetainFrontInvoice2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
open Reentry.Partial.Flex
open Reentry.Partial.Flex.Wide.History2754
open RetainFrontFields2752 (earlyList firstList slots)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem earlyFold (μ q z : ℕ) (d : Fin 4) (big : Bool) (ds : List (Fin 4)) :
    iLayer (fun _ => 8)
      (fun i => Wide.demand q z 28 i 8 - q*(2^(i.val+1)-2) - μ*2^(i.val+1))
      (program q d).early (program q d).fuel7 (earlyOp q big) (earlyI q big) oneTicket ds =
      RetainFrontFields2752.fold q z μ big ds := by
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    rw [iLayer, RetainFrontFields2752.fold, ih]
    rw [early_root]
    exact cook_eq _ _ _ _ _ _ _ (earlyAligned q big d i) _
      ((Nat.sub_le ..).trans (WarmCaps2752.invoice_le ..))

theorem frontStack (μ q v : ℕ) (d : Fin 4) (big : Bool) :
    Shift.stackFees4 μ q d (LightMaskList.maskOf v) big =
      RetainFrontFields2752.fold q (Ordinary2754.cap q) μ big (slots v d) := by
  rw [Shift.stackFees4, frontSlots_eq, earlyFold]

theorem frontStrip (μ q v : ℕ) (d : Fin 4) (big far : Bool) (r : ℕ) (hr : r ≤ 512) :
    Shift.initialFees4 μ q d (LightMaskList.maskOf v) big far r =
      RetainFrontFields2752.strip q d.val big far
        (RetainFrontFields2752.fold q (Ordinary2754.cap q) μ big (slots v d)) r := by
  unfold Shift.initialFees4 RetainFrontFields2752.strip
  dsimp only
  rw [frontStack, cook_eq _ _ _ _ _ _ _ (firstAligned q big d far) r hr, anchor_push]
  rfl

theorem shiftedRows (μ q v k : ℕ) (d : Fin 4) (big : Bool) :
    Shift.initialRows4 μ q d k (LightMaskList.maskOf v) big =
      RetainFrontFields2752.rows μ q (Ordinary2754.cap q) d k v big := by
  unfold Shift.initialRows4
  dsimp only
  rw [near_start, far_start, frontStrip, frontStrip]
  · rfl
  all_goals exact (Nat.sub_le ..).trans (WarmCaps2752.start_le ..)

theorem unshiftedRows (q v k : ℕ) (d : Fin 4) (big : Bool) :
    initialRows q d k (LightMaskList.maskOf v) big =
      RetainFrontFields2752.rows 0 q (Ordinary2754.cap q) d k v big := by
  rw [← shiftedRows]
  simp only [Shift.initialRows4, Shift.initialFees4, Shift.stackFees4,
    initialRows, initialFees, stackFees, zero_mul, Nat.sub_zero, Nat.add_zero]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
