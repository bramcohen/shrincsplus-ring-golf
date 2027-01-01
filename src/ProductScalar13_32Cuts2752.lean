import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell13_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `13_32`. -/
abbrev valT_13_32 : ℕ → ℕ → ℕ := Cell13_32.valT_13_32

theorem seed_ok_13_32 :
    ((List.range (13 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (13 - k')) (valT_13_32 11 k')) = true := by
  decide +kernel

theorem blk0_ok_13_32 :
    checkBlockStep fullLow 13 32 0 (valT_13_32 0) (valT_13_32 1) = true := by
  decide +kernel

theorem blk1_ok_13_32 :
    checkBlockStep fullLow 13 32 1 (valT_13_32 1) (valT_13_32 2) = true := by
  decide +kernel

theorem blk2_ok_13_32 :
    checkBlockStep fullLow 13 32 2 (valT_13_32 2) (valT_13_32 3) = true := by
  decide +kernel

theorem blk3_ok_13_32 :
    checkBlockStep fullLow 13 32 3 (valT_13_32 3) (valT_13_32 4) = true := by
  decide +kernel

theorem blk4_ok_13_32 :
    checkBlockStep fullLow 13 32 4 (valT_13_32 4) (valT_13_32 5) = true := by
  decide +kernel

theorem blk5_ok_13_32 :
    checkBlockStep fullLow 13 32 5 (valT_13_32 5) (valT_13_32 6) = true := by
  decide +kernel

theorem blk6_ok_13_32 :
    checkBlockStep fullLow 13 32 6 (valT_13_32 6) (valT_13_32 7) = true := by
  decide +kernel

theorem blk7_ok_13_32 :
    checkBlockStep fullLow 13 32 7 (valT_13_32 7) (valT_13_32 8) = true := by
  decide +kernel

theorem blk8_ok_13_32 :
    checkBlockStep fullLow 13 32 8 (valT_13_32 8) (valT_13_32 9) = true := by
  decide +kernel

theorem blk9_ok_13_32 :
    checkBlockStep fullLow 13 32 9 (valT_13_32 9) (valT_13_32 10) = true := by
  decide +kernel

theorem blk10_ok_13_32 :
    checkBlockStep fullLow 13 32 10 (valT_13_32 10) (valT_13_32 11) = true := by
  decide +kernel

theorem blk_all_ok_13_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 13 32 b (valT_13_32 b) (valT_13_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_13_32
  · exact blk1_ok_13_32
  · exact blk2_ok_13_32
  · exact blk3_ok_13_32
  · exact blk4_ok_13_32
  · exact blk5_ok_13_32
  · exact blk6_ok_13_32
  · exact blk7_ok_13_32
  · exact blk8_ok_13_32
  · exact blk9_ok_13_32
  · exact blk10_ok_13_32

theorem root_ok_13_32 :
    ((List.range (13 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_13_32 0 k') (Cell13_32.scalar0_13_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_13_32 :
    checkCellRadii fullLow 13 32 valT_13_32 Cell13_32.rad13_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(13, 32)`. -/
theorem cellScalar_ok_13_32 :
    checkCellScalar fullLow 13 32 valT_13_32 Cell13_32.scalar0_13_32 Cell13_32.rad13_32 = true :=
  cellScalar_of_parts seed_ok_13_32 blk_all_ok_13_32 root_ok_13_32 rad_ok_13_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell13_32.rad13_32` for Product cell `(13, 32)`. -/
theorem fullRadius_13_32 {b : ℕ} (hb : b < 11)
    (s : Fin 13 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_13_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell13_32.rad13_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 13 ≤ 28)
    cellScalar_ok_13_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(13, 32)` (`k = 1`, `i = 12`). -/
theorem scalarRootBound_13_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 13 => nuLawProd (1 : Fin 3) 13 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 13)
      Cell13_32.L13_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 13 ≤ 28) Cell13_32.V13_32 fullLow_template_le
    (cellScalar_ok_13_32 :
      checkCellScalar fullLow 13 (Event.width (1 : Fin 3))
        valT_13_32 Cell13_32.scalar0_13_32 Cell13_32.rad13_32 = true)

end

#print axioms seed_ok_13_32
#print axioms blk0_ok_13_32
#print axioms blk1_ok_13_32
#print axioms blk2_ok_13_32
#print axioms blk3_ok_13_32
#print axioms blk4_ok_13_32
#print axioms blk5_ok_13_32
#print axioms blk6_ok_13_32
#print axioms blk7_ok_13_32
#print axioms blk8_ok_13_32
#print axioms blk9_ok_13_32
#print axioms blk10_ok_13_32
#print axioms blk_all_ok_13_32
#print axioms root_ok_13_32
#print axioms rad_ok_13_32
#print axioms cellScalar_ok_13_32
#print axioms fullRadius_13_32
#print axioms scalarRootBound_13_32
end Uniform2754.ChainDetailed.Product
