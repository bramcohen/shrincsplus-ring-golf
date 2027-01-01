import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell17_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `17_32`. -/
abbrev valT_17_32 : ℕ → ℕ → ℕ := Cell17_32.valT_17_32

theorem seed_ok_17_32 :
    ((List.range (17 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (17 - k')) (valT_17_32 11 k')) = true := by
  decide +kernel

theorem blk0_ok_17_32 :
    checkBlockStep fullLow 17 32 0 (valT_17_32 0) (valT_17_32 1) = true := by
  decide +kernel

theorem blk1_ok_17_32 :
    checkBlockStep fullLow 17 32 1 (valT_17_32 1) (valT_17_32 2) = true := by
  decide +kernel

theorem blk2_ok_17_32 :
    checkBlockStep fullLow 17 32 2 (valT_17_32 2) (valT_17_32 3) = true := by
  decide +kernel

theorem blk3_ok_17_32 :
    checkBlockStep fullLow 17 32 3 (valT_17_32 3) (valT_17_32 4) = true := by
  decide +kernel

theorem blk4_ok_17_32 :
    checkBlockStep fullLow 17 32 4 (valT_17_32 4) (valT_17_32 5) = true := by
  decide +kernel

theorem blk5_ok_17_32 :
    checkBlockStep fullLow 17 32 5 (valT_17_32 5) (valT_17_32 6) = true := by
  decide +kernel

theorem blk6_ok_17_32 :
    checkBlockStep fullLow 17 32 6 (valT_17_32 6) (valT_17_32 7) = true := by
  decide +kernel

theorem blk7_ok_17_32 :
    checkBlockStep fullLow 17 32 7 (valT_17_32 7) (valT_17_32 8) = true := by
  decide +kernel

theorem blk8_ok_17_32 :
    checkBlockStep fullLow 17 32 8 (valT_17_32 8) (valT_17_32 9) = true := by
  decide +kernel

theorem blk9_ok_17_32 :
    checkBlockStep fullLow 17 32 9 (valT_17_32 9) (valT_17_32 10) = true := by
  decide +kernel

theorem blk10_ok_17_32 :
    checkBlockStep fullLow 17 32 10 (valT_17_32 10) (valT_17_32 11) = true := by
  decide +kernel

theorem blk_all_ok_17_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 17 32 b (valT_17_32 b) (valT_17_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_17_32
  · exact blk1_ok_17_32
  · exact blk2_ok_17_32
  · exact blk3_ok_17_32
  · exact blk4_ok_17_32
  · exact blk5_ok_17_32
  · exact blk6_ok_17_32
  · exact blk7_ok_17_32
  · exact blk8_ok_17_32
  · exact blk9_ok_17_32
  · exact blk10_ok_17_32

theorem root_ok_17_32 :
    ((List.range (17 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_17_32 0 k') (Cell17_32.scalar0_17_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_17_32 :
    checkCellRadii fullLow 17 32 valT_17_32 Cell17_32.rad17_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(17, 32)`. -/
theorem cellScalar_ok_17_32 :
    checkCellScalar fullLow 17 32 valT_17_32 Cell17_32.scalar0_17_32 Cell17_32.rad17_32 = true :=
  cellScalar_of_parts seed_ok_17_32 blk_all_ok_17_32 root_ok_17_32 rad_ok_17_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell17_32.rad17_32` for Product cell `(17, 32)`. -/
theorem fullRadius_17_32 {b : ℕ} (hb : b < 11)
    (s : Fin 17 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_17_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell17_32.rad17_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 17 ≤ 28)
    cellScalar_ok_17_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(17, 32)` (`k = 1`, `i = 16`). -/
theorem scalarRootBound_17_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 17 => nuLawProd (1 : Fin 3) 17 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 17)
      Cell17_32.L17_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 17 ≤ 28) Cell17_32.V17_32 fullLow_template_le
    (cellScalar_ok_17_32 :
      checkCellScalar fullLow 17 (Event.width (1 : Fin 3))
        valT_17_32 Cell17_32.scalar0_17_32 Cell17_32.rad17_32 = true)

end

#print axioms seed_ok_17_32
#print axioms blk0_ok_17_32
#print axioms blk1_ok_17_32
#print axioms blk2_ok_17_32
#print axioms blk3_ok_17_32
#print axioms blk4_ok_17_32
#print axioms blk5_ok_17_32
#print axioms blk6_ok_17_32
#print axioms blk7_ok_17_32
#print axioms blk8_ok_17_32
#print axioms blk9_ok_17_32
#print axioms blk10_ok_17_32
#print axioms blk_all_ok_17_32
#print axioms root_ok_17_32
#print axioms rad_ok_17_32
#print axioms cellScalar_ok_17_32
#print axioms fullRadius_17_32
#print axioms scalarRootBound_17_32
end Uniform2754.ChainDetailed.Product
