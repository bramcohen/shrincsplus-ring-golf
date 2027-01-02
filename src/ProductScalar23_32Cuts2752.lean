import ProductScalar23_32Cuts2752B0
import ProductScalar23_32Cuts2752B4
import ProductScalar23_32Cuts2752B8
import Uniform2752FinalPProductCell23_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

theorem blk_all_ok_23_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 23 32 b (valT_23_32 b) (valT_23_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_23_32
  · exact blk1_ok_23_32
  · exact blk2_ok_23_32
  · exact blk3_ok_23_32
  · exact blk4_ok_23_32
  · exact blk5_ok_23_32
  · exact blk6_ok_23_32
  · exact blk7_ok_23_32
  · exact blk8_ok_23_32
  · exact blk9_ok_23_32
  · exact blk10_ok_23_32

theorem root_ok_23_32 :
    ((List.range (23 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_23_32 0 k') (Cell23_32.scalar0_23_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_23_32 :
    checkCellRadii fullLow 23 32 valT_23_32 Cell23_32.rad23_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(23, 32)`. -/
theorem cellScalar_ok_23_32 :
    checkCellScalar fullLow 23 32 valT_23_32 Cell23_32.scalar0_23_32 Cell23_32.rad23_32 = true :=
  cellScalar_of_parts seed_ok_23_32 blk_all_ok_23_32 root_ok_23_32 rad_ok_23_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell23_32.rad23_32` for Product cell `(23, 32)`. -/
theorem fullRadius_23_32 {b : ℕ} (hb : b < 11)
    (s : Fin 23 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_23_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell23_32.rad23_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 23 ≤ 28)
    cellScalar_ok_23_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(23, 32)` (`k = 1`, `i = 22`). -/
theorem scalarRootBound_23_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 23 => nuLawProd (1 : Fin 3) 23 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 23)
      Cell23_32.L23_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 23 ≤ 28) Cell23_32.V23_32 fullLow_template_le
    (cellScalar_ok_23_32 :
      checkCellScalar fullLow 23 (Event.width (1 : Fin 3))
        valT_23_32 Cell23_32.scalar0_23_32 Cell23_32.rad23_32 = true)

end

#print axioms blk_all_ok_23_32
#print axioms root_ok_23_32
#print axioms rad_ok_23_32
#print axioms cellScalar_ok_23_32
#print axioms fullRadius_23_32
#print axioms scalarRootBound_23_32
end Uniform2754.ChainDetailed.Product
