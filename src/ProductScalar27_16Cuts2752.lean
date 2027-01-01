import ProductScalar27_16Cuts2752B0
import ProductScalar27_16Cuts2752B4
import ProductScalar27_16Cuts2752B8
import Uniform2752FinalPProductCell27_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

theorem blk_all_ok_27_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 27 16 b (valT_27_16 b) (valT_27_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_27_16
  · exact blk1_ok_27_16
  · exact blk2_ok_27_16
  · exact blk3_ok_27_16
  · exact blk4_ok_27_16
  · exact blk5_ok_27_16
  · exact blk6_ok_27_16
  · exact blk7_ok_27_16
  · exact blk8_ok_27_16
  · exact blk9_ok_27_16
  · exact blk10_ok_27_16

theorem root_ok_27_16 :
    ((List.range (27 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_27_16 0 k') (Cell27_16.scalar0_27_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_27_16 :
    checkCellRadii fullLow 27 16 valT_27_16 Cell27_16.rad27_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(27, 16)`. -/
theorem cellScalar_ok_27_16 :
    checkCellScalar fullLow 27 16 valT_27_16 Cell27_16.scalar0_27_16 Cell27_16.rad27_16 = true :=
  cellScalar_of_parts seed_ok_27_16 blk_all_ok_27_16 root_ok_27_16 rad_ok_27_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell27_16.rad27_16` for Product cell `(27, 16)`. -/
theorem fullRadius_27_16 {b : ℕ} (hb : b < 11)
    (s : Fin 27 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_27_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell27_16.rad27_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 27 ≤ 28)
    cellScalar_ok_27_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(27, 16)` (`k = 0`, `i = 26`). -/
theorem scalarRootBound_27_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 27 => nuLawProd (0 : Fin 3) 27 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 27)
      Cell27_16.L27_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 27 ≤ 28) Cell27_16.V27_16 fullLow_template_le
    (cellScalar_ok_27_16 :
      checkCellScalar fullLow 27 (Event.width (0 : Fin 3))
        valT_27_16 Cell27_16.scalar0_27_16 Cell27_16.rad27_16 = true)

end

#print axioms blk_all_ok_27_16
#print axioms root_ok_27_16
#print axioms rad_ok_27_16
#print axioms cellScalar_ok_27_16
#print axioms fullRadius_27_16
#print axioms scalarRootBound_27_16
end Uniform2754.ChainDetailed.Product
