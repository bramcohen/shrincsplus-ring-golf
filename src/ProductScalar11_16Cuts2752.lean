import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell11_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

abbrev valT_11_16 : ℕ → ℕ → ℕ := Cell11_16.valT_11_16

theorem seed_ok_11_16 :
    ((List.range (11 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (11 - k')) (valT_11_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_11_16 : checkBlockStep fullLow 11 16 0 (valT_11_16 0) (valT_11_16 1) = true := by decide +kernel

theorem blk1_ok_11_16 : checkBlockStep fullLow 11 16 1 (valT_11_16 1) (valT_11_16 2) = true := by decide +kernel

theorem blk2_ok_11_16 : checkBlockStep fullLow 11 16 2 (valT_11_16 2) (valT_11_16 3) = true := by decide +kernel

theorem blk3_ok_11_16 : checkBlockStep fullLow 11 16 3 (valT_11_16 3) (valT_11_16 4) = true := by decide +kernel

theorem blk4_ok_11_16 : checkBlockStep fullLow 11 16 4 (valT_11_16 4) (valT_11_16 5) = true := by decide +kernel

theorem blk5_ok_11_16 : checkBlockStep fullLow 11 16 5 (valT_11_16 5) (valT_11_16 6) = true := by decide +kernel

theorem blk6_ok_11_16 : checkBlockStep fullLow 11 16 6 (valT_11_16 6) (valT_11_16 7) = true := by decide +kernel

theorem blk7_ok_11_16 : checkBlockStep fullLow 11 16 7 (valT_11_16 7) (valT_11_16 8) = true := by decide +kernel

theorem blk8_ok_11_16 : checkBlockStep fullLow 11 16 8 (valT_11_16 8) (valT_11_16 9) = true := by decide +kernel

theorem blk9_ok_11_16 : checkBlockStep fullLow 11 16 9 (valT_11_16 9) (valT_11_16 10) = true := by decide +kernel

theorem blk10_ok_11_16 : checkBlockStep fullLow 11 16 10 (valT_11_16 10) (valT_11_16 11) = true := by decide +kernel

theorem blk_all_ok_11_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 11 16 b (valT_11_16 b) (valT_11_16 (b + 1)) = true :=
  blkAllOf11 blk0_ok_11_16 blk1_ok_11_16 blk2_ok_11_16 blk3_ok_11_16 blk4_ok_11_16 blk5_ok_11_16 blk6_ok_11_16 blk7_ok_11_16 blk8_ok_11_16 blk9_ok_11_16 blk10_ok_11_16 b hb

theorem root_ok_11_16 :
    ((List.range (11 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_11_16 0 k') (Cell11_16.scalar0_11_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_11_16 :
    checkCellRadii fullLow 11 16 valT_11_16 Cell11_16.rad11_16 = true := by
  decide +kernel

theorem cellScalar_ok_11_16 :
    checkCellScalar fullLow 11 16 valT_11_16 Cell11_16.scalar0_11_16 Cell11_16.rad11_16 = true :=
  cellScalar_of_parts seed_ok_11_16 blk_all_ok_11_16 root_ok_11_16 rad_ok_11_16

noncomputable section

theorem fullRadius_11_16 {b : ℕ} (hb : b < 11)
    (s : Fin 11 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_11_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell11_16.rad11_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 11 ≤ 28)
    cellScalar_ok_11_16 hb s hk8

theorem scalarRootBound_11_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 11 => nuLawProd (0 : Fin 3) 11 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 11)
      Cell11_16.L11_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 11 ≤ 28) Cell11_16.V11_16 fullLow_template_le
    (cellScalar_ok_11_16 :
      checkCellScalar fullLow 11 (Event.width (0 : Fin 3))
        valT_11_16 Cell11_16.scalar0_11_16 Cell11_16.rad11_16 = true)

end

#print axioms seed_ok_11_16
#print axioms blk0_ok_11_16
#print axioms blk1_ok_11_16
#print axioms blk2_ok_11_16
#print axioms blk3_ok_11_16
#print axioms blk4_ok_11_16
#print axioms blk5_ok_11_16
#print axioms blk6_ok_11_16
#print axioms blk7_ok_11_16
#print axioms blk8_ok_11_16
#print axioms blk9_ok_11_16
#print axioms blk10_ok_11_16
#print axioms blk_all_ok_11_16
#print axioms root_ok_11_16
#print axioms rad_ok_11_16
#print axioms cellScalar_ok_11_16
#print axioms fullRadius_11_16
#print axioms scalarRootBound_11_16
end Uniform2754.ChainDetailed.Product
