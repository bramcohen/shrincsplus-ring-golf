import ProductScalar24_32Cuts2752B0
import ProductScalar24_32Cuts2752B4
import ProductScalar24_32Cuts2752B8
import Uniform2752FinalPProductCell24_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

theorem blk_all_ok_24_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 24 32 b (valT_24_32 b) (valT_24_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_24_32
  · exact blk1_ok_24_32
  · exact blk2_ok_24_32
  · exact blk3_ok_24_32
  · exact blk4_ok_24_32
  · exact blk5_ok_24_32
  · exact blk6_ok_24_32
  · exact blk7_ok_24_32
  · exact blk8_ok_24_32
  · exact blk9_ok_24_32
  · exact blk10_ok_24_32

theorem root_ok_24_32 :
    ((List.range (24 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_24_32 0 k') (Cell24_32.scalar0_24_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_24_32 :
    checkCellRadii fullLow 24 32 valT_24_32 Cell24_32.rad24_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(24, 32)`. -/
theorem cellScalar_ok_24_32 :
    checkCellScalar fullLow 24 32 valT_24_32 Cell24_32.scalar0_24_32 Cell24_32.rad24_32 = true :=
  cellScalar_of_parts seed_ok_24_32 blk_all_ok_24_32 root_ok_24_32 rad_ok_24_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell24_32.rad24_32` for Product cell `(24, 32)`. -/
theorem fullRadius_24_32 {b : ℕ} (hb : b < 11)
    (s : Fin 24 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_24_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell24_32.rad24_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 24 ≤ 28)
    cellScalar_ok_24_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(24, 32)` (`k = 1`, `i = 23`). -/
theorem scalarRootBound_24_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 24 => nuLawProd (1 : Fin 3) 24 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 24)
      Cell24_32.L24_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 24 ≤ 28) Cell24_32.V24_32 fullLow_template_le
    (cellScalar_ok_24_32 :
      checkCellScalar fullLow 24 (Event.width (1 : Fin 3))
        valT_24_32 Cell24_32.scalar0_24_32 Cell24_32.rad24_32 = true)

end

#print axioms blk_all_ok_24_32
#print axioms root_ok_24_32
#print axioms rad_ok_24_32
#print axioms cellScalar_ok_24_32
#print axioms fullRadius_24_32
#print axioms scalarRootBound_24_32
end Uniform2754.ChainDetailed.Product
