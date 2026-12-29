import RetainFrontBlock2752
import RetainFrontRows2752
import Uniform2754ChainRadiusProofJointShiftLightMask

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.WideFinal
open Finset
open PhysicalSum.ChainRim.Duty.LatePair.Joint (groupInitial)
open PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752 (shiftedRows unshiftedRows)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem largest_eq (f : ℕ → ℕ) (n : ℕ) :
    (range (n+1)).sup f = RetainFrontFields2752.largest f n := by
  induction n with
  | zero => rw [range_one, sup_singleton]; rfl
  | succ n ih =>
    rw [range_add_one, sup_insert, ih, RetainFrontFields2752.largest, sup_comm]

theorem earlyBlock_eq (r q : ℕ) (d : Fin 4) (b v : ℕ) (big : Bool) (n i : ℕ) :
    earlyBlock r q d b (LightMaskList.maskOf v) big n i =
      RetainFrontFields2752.block r q (Ordinary2754.cap q) d b v big n i := by
  rw [earlyBlock, RetainFrontFields2752.block]
  split
  · subst r
    rw [unshiftedRows, Nat.zero_min, RetainFrontFields2752.largest]
  · rw [groupInitial, largest_eq]
    simp only [shiftedRows]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.WideFinal
