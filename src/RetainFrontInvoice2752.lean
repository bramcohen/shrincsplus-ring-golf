import RetainRearInvoice2752
import RetainFrontProgram2752
import Uniform2754ChainRadiusProofJointShiftFront
import Uniform2754LightMaskList

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
open Contacts Reentry.Partial.Flex
open Reentry.Partial.Flex.Wide.History2754.RearInvoice2752 (window_eq)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem early_root (μ q z : ℕ) (i : Fin 4) :
    Wide.demand q z 28 i 8 - q*(2^(i.val+1)-2) - μ*2^(i.val+1) =
      RetainFrontFields2752.root q z i.val μ := by
  fin_cases i <;>
    norm_num [Wide.demand, Wave.longGoal, Wave.threshold, Wave.residual, window_eq,
      RetainFrontFields2752.root, WarmCaps2752.invoice, WarmCaps2752.loss, Nat.shiftLeft_eq]

theorem near_start (μ q z k : ℕ) (d : Fin 4) :
    Ordinary2754.Second.need q z (28+d.val+1) 512 - (k*(2^(d.val+1)-2) + μ*2^(d.val+1)) =
      RetainFrontFields2752.start q z d.val k μ false := by
  rw [← Nat.sub_sub]
  fin_cases d <;>
    norm_num [Ordinary2754.Second.need, Wave.residual, window_eq, RetainFrontFields2752.start,
      WarmCaps2752.start, Nat.shiftLeft_eq, Nat.mul_comm q 2]

theorem far_start (μ q z k : ℕ) (d : Fin 4) :
    256-Wave.window q z (36-(28+d.val+1)) 256-q*2-(k*(2^(d.val+1)-2) + μ*2^(d.val+1)) =
      RetainFrontFields2752.start q z d.val k μ true := by
  rw [← Nat.sub_sub]
  fin_cases d <;>
    norm_num [window_eq, RetainFrontFields2752.start, WarmCaps2752.start, Nat.shiftLeft_eq,
      Nat.mul_comm q 2]

theorem frontSlots_eq (v : ℕ) (d : Fin 4) :
    Assignment.earlySlots (LightMaskList.maskOf v) d [0,1,2,3] =
      RetainFrontFields2752.slots v d := by
  unfold Assignment.earlySlots RetainFrontFields2752.slots
  apply congrArg (fun p => List.filter p ([0,1,2,3] : List (Fin 4)))
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [Wide.History2754.Witness.suffix, LightMaskList.maskOf]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
