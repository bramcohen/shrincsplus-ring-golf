import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell19_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

abbrev valT_19_16 : ℕ → ℕ → ℕ := Cell19_16.valT_19_16

theorem seed_ok_19_16 :
    ((List.range (19 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (19 - k')) (valT_19_16 11 k')) = true := by
  decide +kernel

private def p0 := checkRowStep fullLow 16 0 19 (valT_19_16 0) (valT_19_16 1)
private theorem p0a : CellCommon.checkRange 0 2 p0 = true := by decide +kernel
private theorem p0b : CellCommon.checkRange 2 5 p0 = true := by decide +kernel
private theorem p0c : CellCommon.checkRange 5 9 p0 = true := by decide +kernel
private theorem p0d : CellCommon.checkRange 9 15 p0 = true := by decide +kernel
private theorem p0e : CellCommon.checkRange 15 20 p0 = true := by decide +kernel
theorem blk0_ok_19_16 : checkBlockStep fullLow 19 16 0 (valT_19_16 0) (valT_19_16 1) = true :=
  blkOfCuts5 (p := p0) (n := 20) (by decide) p0a p0b p0c p0d p0e

private def p1 := checkRowStep fullLow 16 1 19 (valT_19_16 1) (valT_19_16 2)
private theorem p1a : CellCommon.checkRange 0 2 p1 = true := by decide +kernel
private theorem p1b : CellCommon.checkRange 2 5 p1 = true := by decide +kernel
private theorem p1c : CellCommon.checkRange 5 9 p1 = true := by decide +kernel
private theorem p1d : CellCommon.checkRange 9 15 p1 = true := by decide +kernel
private theorem p1e : CellCommon.checkRange 15 20 p1 = true := by decide +kernel
theorem blk1_ok_19_16 : checkBlockStep fullLow 19 16 1 (valT_19_16 1) (valT_19_16 2) = true :=
  blkOfCuts5 (p := p1) (n := 20) (by decide) p1a p1b p1c p1d p1e

private def p2 := checkRowStep fullLow 16 2 19 (valT_19_16 2) (valT_19_16 3)
private theorem p2a : CellCommon.checkRange 0 2 p2 = true := by decide +kernel
private theorem p2b : CellCommon.checkRange 2 5 p2 = true := by decide +kernel
private theorem p2c : CellCommon.checkRange 5 9 p2 = true := by decide +kernel
private theorem p2d : CellCommon.checkRange 9 15 p2 = true := by decide +kernel
private theorem p2e : CellCommon.checkRange 15 20 p2 = true := by decide +kernel
theorem blk2_ok_19_16 : checkBlockStep fullLow 19 16 2 (valT_19_16 2) (valT_19_16 3) = true :=
  blkOfCuts5 (p := p2) (n := 20) (by decide) p2a p2b p2c p2d p2e

private def p3 := checkRowStep fullLow 16 3 19 (valT_19_16 3) (valT_19_16 4)
private theorem p3a : CellCommon.checkRange 0 2 p3 = true := by decide +kernel
private theorem p3b : CellCommon.checkRange 2 5 p3 = true := by decide +kernel
private theorem p3c : CellCommon.checkRange 5 9 p3 = true := by decide +kernel
private theorem p3d : CellCommon.checkRange 9 15 p3 = true := by decide +kernel
private theorem p3e : CellCommon.checkRange 15 20 p3 = true := by decide +kernel
theorem blk3_ok_19_16 : checkBlockStep fullLow 19 16 3 (valT_19_16 3) (valT_19_16 4) = true :=
  blkOfCuts5 (p := p3) (n := 20) (by decide) p3a p3b p3c p3d p3e

private def p4 := checkRowStep fullLow 16 4 19 (valT_19_16 4) (valT_19_16 5)
private theorem p4a : CellCommon.checkRange 0 2 p4 = true := by decide +kernel
private theorem p4b : CellCommon.checkRange 2 5 p4 = true := by decide +kernel
private theorem p4c : CellCommon.checkRange 5 9 p4 = true := by decide +kernel
private theorem p4d : CellCommon.checkRange 9 15 p4 = true := by decide +kernel
private theorem p4e : CellCommon.checkRange 15 20 p4 = true := by decide +kernel
theorem blk4_ok_19_16 : checkBlockStep fullLow 19 16 4 (valT_19_16 4) (valT_19_16 5) = true :=
  blkOfCuts5 (p := p4) (n := 20) (by decide) p4a p4b p4c p4d p4e

private def p5 := checkRowStep fullLow 16 5 19 (valT_19_16 5) (valT_19_16 6)
private theorem p5a : CellCommon.checkRange 0 2 p5 = true := by decide +kernel
private theorem p5b : CellCommon.checkRange 2 5 p5 = true := by decide +kernel
private theorem p5c : CellCommon.checkRange 5 9 p5 = true := by decide +kernel
private theorem p5d : CellCommon.checkRange 9 15 p5 = true := by decide +kernel
private theorem p5e : CellCommon.checkRange 15 20 p5 = true := by decide +kernel
theorem blk5_ok_19_16 : checkBlockStep fullLow 19 16 5 (valT_19_16 5) (valT_19_16 6) = true :=
  blkOfCuts5 (p := p5) (n := 20) (by decide) p5a p5b p5c p5d p5e

private def p6 := checkRowStep fullLow 16 6 19 (valT_19_16 6) (valT_19_16 7)
private theorem p6a : CellCommon.checkRange 0 2 p6 = true := by decide +kernel
private theorem p6b : CellCommon.checkRange 2 5 p6 = true := by decide +kernel
private theorem p6c : CellCommon.checkRange 5 9 p6 = true := by decide +kernel
private theorem p6d : CellCommon.checkRange 9 15 p6 = true := by decide +kernel
private theorem p6e : CellCommon.checkRange 15 20 p6 = true := by decide +kernel
theorem blk6_ok_19_16 : checkBlockStep fullLow 19 16 6 (valT_19_16 6) (valT_19_16 7) = true :=
  blkOfCuts5 (p := p6) (n := 20) (by decide) p6a p6b p6c p6d p6e

private def p7 := checkRowStep fullLow 16 7 19 (valT_19_16 7) (valT_19_16 8)
private theorem p7a : CellCommon.checkRange 0 2 p7 = true := by decide +kernel
private theorem p7b : CellCommon.checkRange 2 5 p7 = true := by decide +kernel
private theorem p7c : CellCommon.checkRange 5 9 p7 = true := by decide +kernel
private theorem p7d : CellCommon.checkRange 9 15 p7 = true := by decide +kernel
private theorem p7e : CellCommon.checkRange 15 20 p7 = true := by decide +kernel
theorem blk7_ok_19_16 : checkBlockStep fullLow 19 16 7 (valT_19_16 7) (valT_19_16 8) = true :=
  blkOfCuts5 (p := p7) (n := 20) (by decide) p7a p7b p7c p7d p7e

private def p8 := checkRowStep fullLow 16 8 19 (valT_19_16 8) (valT_19_16 9)
private theorem p8a : CellCommon.checkRange 0 2 p8 = true := by decide +kernel
private theorem p8b : CellCommon.checkRange 2 5 p8 = true := by decide +kernel
private theorem p8c : CellCommon.checkRange 5 9 p8 = true := by decide +kernel
private theorem p8d : CellCommon.checkRange 9 15 p8 = true := by decide +kernel
private theorem p8e : CellCommon.checkRange 15 20 p8 = true := by decide +kernel
theorem blk8_ok_19_16 : checkBlockStep fullLow 19 16 8 (valT_19_16 8) (valT_19_16 9) = true :=
  blkOfCuts5 (p := p8) (n := 20) (by decide) p8a p8b p8c p8d p8e

private def p9 := checkRowStep fullLow 16 9 19 (valT_19_16 9) (valT_19_16 10)
private theorem p9a : CellCommon.checkRange 0 2 p9 = true := by decide +kernel
private theorem p9b : CellCommon.checkRange 2 5 p9 = true := by decide +kernel
private theorem p9c : CellCommon.checkRange 5 9 p9 = true := by decide +kernel
private theorem p9d : CellCommon.checkRange 9 15 p9 = true := by decide +kernel
private theorem p9e : CellCommon.checkRange 15 20 p9 = true := by decide +kernel
theorem blk9_ok_19_16 : checkBlockStep fullLow 19 16 9 (valT_19_16 9) (valT_19_16 10) = true :=
  blkOfCuts5 (p := p9) (n := 20) (by decide) p9a p9b p9c p9d p9e

private def p10 := checkRowStep fullLow 16 10 19 (valT_19_16 10) (valT_19_16 11)
private theorem p10a : CellCommon.checkRange 0 2 p10 = true := by decide +kernel
private theorem p10b : CellCommon.checkRange 2 5 p10 = true := by decide +kernel
private theorem p10c : CellCommon.checkRange 5 9 p10 = true := by decide +kernel
private theorem p10d : CellCommon.checkRange 9 15 p10 = true := by decide +kernel
private theorem p10e : CellCommon.checkRange 15 20 p10 = true := by decide +kernel
theorem blk10_ok_19_16 : checkBlockStep fullLow 19 16 10 (valT_19_16 10) (valT_19_16 11) = true :=
  blkOfCuts5 (p := p10) (n := 20) (by decide) p10a p10b p10c p10d p10e

theorem blk_all_ok_19_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 19 16 b (valT_19_16 b) (valT_19_16 (b + 1)) = true :=
  blkAllOf11 blk0_ok_19_16 blk1_ok_19_16 blk2_ok_19_16 blk3_ok_19_16 blk4_ok_19_16 blk5_ok_19_16 blk6_ok_19_16 blk7_ok_19_16 blk8_ok_19_16 blk9_ok_19_16 blk10_ok_19_16 b hb

theorem root_ok_19_16 :
    ((List.range (19 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_19_16 0 k') (Cell19_16.scalar0_19_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_19_16 :
    checkCellRadii fullLow 19 16 valT_19_16 Cell19_16.rad19_16 = true := by
  decide +kernel

theorem cellScalar_ok_19_16 :
    checkCellScalar fullLow 19 16 valT_19_16 Cell19_16.scalar0_19_16 Cell19_16.rad19_16 = true :=
  cellScalar_of_parts seed_ok_19_16 blk_all_ok_19_16 root_ok_19_16 rad_ok_19_16

noncomputable section

theorem fullRadius_19_16 {b : ℕ} (hb : b < 11)
    (s : Fin 19 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_19_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell19_16.rad19_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 19 ≤ 28)
    cellScalar_ok_19_16 hb s hk8

theorem scalarRootBound_19_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 19 => nuLawProd (0 : Fin 3) 19 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 19)
      Cell19_16.L19_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 19 ≤ 28) Cell19_16.V19_16 fullLow_template_le
    (cellScalar_ok_19_16 :
      checkCellScalar fullLow 19 (Event.width (0 : Fin 3))
        valT_19_16 Cell19_16.scalar0_19_16 Cell19_16.rad19_16 = true)

end

#print axioms seed_ok_19_16
#print axioms blk0_ok_19_16
#print axioms blk1_ok_19_16
#print axioms blk2_ok_19_16
#print axioms blk3_ok_19_16
#print axioms blk4_ok_19_16
#print axioms blk5_ok_19_16
#print axioms blk6_ok_19_16
#print axioms blk7_ok_19_16
#print axioms blk8_ok_19_16
#print axioms blk9_ok_19_16
#print axioms blk10_ok_19_16
#print axioms blk_all_ok_19_16
#print axioms root_ok_19_16
#print axioms rad_ok_19_16
#print axioms cellScalar_ok_19_16
#print axioms fullRadius_19_16
#print axioms scalarRootBound_19_16
end Uniform2754.ChainDetailed.Product
