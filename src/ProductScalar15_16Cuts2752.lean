import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell15_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `15_16`. -/
abbrev valT_15_16 : ℕ → ℕ → ℕ := Cell15_16.valT_15_16

theorem seed_ok_15_16 :
    ((List.range (15 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (15 - k')) (valT_15_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_15_16 :
    checkBlockStep fullLow 15 16 0 (valT_15_16 0) (valT_15_16 1) = true := by
  decide +kernel

theorem blk1_ok_15_16 :
    checkBlockStep fullLow 15 16 1 (valT_15_16 1) (valT_15_16 2) = true := by
  decide +kernel

theorem blk2_ok_15_16 :
    checkBlockStep fullLow 15 16 2 (valT_15_16 2) (valT_15_16 3) = true := by
  decide +kernel

theorem blk3_ok_15_16 :
    checkBlockStep fullLow 15 16 3 (valT_15_16 3) (valT_15_16 4) = true := by
  decide +kernel

theorem blk4_ok_15_16 :
    checkBlockStep fullLow 15 16 4 (valT_15_16 4) (valT_15_16 5) = true := by
  decide +kernel

theorem blk5_ok_15_16 :
    checkBlockStep fullLow 15 16 5 (valT_15_16 5) (valT_15_16 6) = true := by
  decide +kernel

theorem blk6_ok_15_16 :
    checkBlockStep fullLow 15 16 6 (valT_15_16 6) (valT_15_16 7) = true := by
  decide +kernel

theorem blk7_ok_15_16 :
    checkBlockStep fullLow 15 16 7 (valT_15_16 7) (valT_15_16 8) = true := by
  decide +kernel

theorem blk8_ok_15_16 :
    checkBlockStep fullLow 15 16 8 (valT_15_16 8) (valT_15_16 9) = true := by
  decide +kernel

theorem blk9_ok_15_16 :
    checkBlockStep fullLow 15 16 9 (valT_15_16 9) (valT_15_16 10) = true := by
  decide +kernel

theorem blk10_ok_15_16 :
    checkBlockStep fullLow 15 16 10 (valT_15_16 10) (valT_15_16 11) = true := by
  decide +kernel

theorem blk_all_ok_15_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 15 16 b (valT_15_16 b) (valT_15_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_15_16
  · exact blk1_ok_15_16
  · exact blk2_ok_15_16
  · exact blk3_ok_15_16
  · exact blk4_ok_15_16
  · exact blk5_ok_15_16
  · exact blk6_ok_15_16
  · exact blk7_ok_15_16
  · exact blk8_ok_15_16
  · exact blk9_ok_15_16
  · exact blk10_ok_15_16

theorem root_ok_15_16 :
    ((List.range (15 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_15_16 0 k') (Cell15_16.scalar0_15_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_15_16 :
    checkCellRadii fullLow 15 16 valT_15_16 Cell15_16.rad15_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(15, 16)`. -/
theorem cellScalar_ok_15_16 :
    checkCellScalar fullLow 15 16 valT_15_16 Cell15_16.scalar0_15_16 Cell15_16.rad15_16 = true :=
  cellScalar_of_parts seed_ok_15_16 blk_all_ok_15_16 root_ok_15_16 rad_ok_15_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell15_16.rad15_16` for Product cell `(15, 16)`. -/
theorem fullRadius_15_16 {b : ℕ} (hb : b < 11)
    (s : Fin 15 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_15_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell15_16.rad15_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 15 ≤ 28)
    cellScalar_ok_15_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(15, 16)` (`k = 0`, `i = 14`). -/
theorem scalarRootBound_15_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 15 => nuLawProd (0 : Fin 3) 15 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 15)
      Cell15_16.L15_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 15 ≤ 28) Cell15_16.V15_16 fullLow_template_le
    (cellScalar_ok_15_16 :
      checkCellScalar fullLow 15 (Event.width (0 : Fin 3))
        valT_15_16 Cell15_16.scalar0_15_16 Cell15_16.rad15_16 = true)

end

#print axioms seed_ok_15_16
#print axioms blk0_ok_15_16
#print axioms blk1_ok_15_16
#print axioms blk2_ok_15_16
#print axioms blk3_ok_15_16
#print axioms blk4_ok_15_16
#print axioms blk5_ok_15_16
#print axioms blk6_ok_15_16
#print axioms blk7_ok_15_16
#print axioms blk8_ok_15_16
#print axioms blk9_ok_15_16
#print axioms blk10_ok_15_16
#print axioms blk_all_ok_15_16
#print axioms root_ok_15_16
#print axioms rad_ok_15_16
#print axioms cellScalar_ok_15_16
#print axioms fullRadius_15_16
#print axioms scalarRootBound_15_16
end Uniform2754.ChainDetailed.Product
