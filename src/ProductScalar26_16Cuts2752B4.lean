import ProductScalar26_16Cuts2752Table

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

private def p4 := checkRowStep fullLow 16 4 26 (valT_26_16 4) (valT_26_16 5)
private theorem p4a : CellCommon.checkRange 0 2 p4 = true := by decide +kernel
private theorem p4b : CellCommon.checkRange 2 5 p4 = true := by decide +kernel
private theorem p4c : CellCommon.checkRange 5 9 p4 = true := by decide +kernel
private theorem p4d : CellCommon.checkRange 9 15 p4 = true := by decide +kernel
private theorem p4e : CellCommon.checkRange 15 27 p4 = true := by decide +kernel
theorem blk4_ok_26_16 : checkBlockStep fullLow 26 16 4 (valT_26_16 4) (valT_26_16 5) = true :=
  blkOfCuts5 (p := p4) (n := 27) (by decide) p4a p4b p4c p4d p4e

private def p5 := checkRowStep fullLow 16 5 26 (valT_26_16 5) (valT_26_16 6)
private theorem p5a : CellCommon.checkRange 0 2 p5 = true := by decide +kernel
private theorem p5b : CellCommon.checkRange 2 5 p5 = true := by decide +kernel
private theorem p5c : CellCommon.checkRange 5 9 p5 = true := by decide +kernel
private theorem p5d : CellCommon.checkRange 9 15 p5 = true := by decide +kernel
private theorem p5e : CellCommon.checkRange 15 27 p5 = true := by decide +kernel
theorem blk5_ok_26_16 : checkBlockStep fullLow 26 16 5 (valT_26_16 5) (valT_26_16 6) = true :=
  blkOfCuts5 (p := p5) (n := 27) (by decide) p5a p5b p5c p5d p5e

private def p6 := checkRowStep fullLow 16 6 26 (valT_26_16 6) (valT_26_16 7)
private theorem p6a : CellCommon.checkRange 0 2 p6 = true := by decide +kernel
private theorem p6b : CellCommon.checkRange 2 5 p6 = true := by decide +kernel
private theorem p6c : CellCommon.checkRange 5 9 p6 = true := by decide +kernel
private theorem p6d : CellCommon.checkRange 9 15 p6 = true := by decide +kernel
private theorem p6e : CellCommon.checkRange 15 27 p6 = true := by decide +kernel
theorem blk6_ok_26_16 : checkBlockStep fullLow 26 16 6 (valT_26_16 6) (valT_26_16 7) = true :=
  blkOfCuts5 (p := p6) (n := 27) (by decide) p6a p6b p6c p6d p6e

private def p7 := checkRowStep fullLow 16 7 26 (valT_26_16 7) (valT_26_16 8)
private theorem p7a : CellCommon.checkRange 0 2 p7 = true := by decide +kernel
private theorem p7b : CellCommon.checkRange 2 5 p7 = true := by decide +kernel
private theorem p7c : CellCommon.checkRange 5 9 p7 = true := by decide +kernel
private theorem p7d : CellCommon.checkRange 9 15 p7 = true := by decide +kernel
private theorem p7e : CellCommon.checkRange 15 27 p7 = true := by decide +kernel
theorem blk7_ok_26_16 : checkBlockStep fullLow 26 16 7 (valT_26_16 7) (valT_26_16 8) = true :=
  blkOfCuts5 (p := p7) (n := 27) (by decide) p7a p7b p7c p7d p7e

#print axioms blk4_ok_26_16
#print axioms blk5_ok_26_16
#print axioms blk6_ok_26_16
#print axioms blk7_ok_26_16
end Uniform2754.ChainDetailed.Product
