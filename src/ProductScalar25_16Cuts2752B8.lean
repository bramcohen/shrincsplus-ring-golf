import ProductScalar25_16Cuts2752Table

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

private def p8 := checkRowStep fullLow 16 8 25 (valT_25_16 8) (valT_25_16 9)
private theorem p8a : CellCommon.checkRange 0 2 p8 = true := by decide +kernel
private theorem p8b : CellCommon.checkRange 2 5 p8 = true := by decide +kernel
private theorem p8c : CellCommon.checkRange 5 9 p8 = true := by decide +kernel
private theorem p8d : CellCommon.checkRange 9 15 p8 = true := by decide +kernel
private theorem p8e : CellCommon.checkRange 15 26 p8 = true := by decide +kernel
theorem blk8_ok_25_16 : checkBlockStep fullLow 25 16 8 (valT_25_16 8) (valT_25_16 9) = true :=
  blkOfCuts5 (p := p8) (n := 26) (by decide) p8a p8b p8c p8d p8e

private def p9 := checkRowStep fullLow 16 9 25 (valT_25_16 9) (valT_25_16 10)
private theorem p9a : CellCommon.checkRange 0 2 p9 = true := by decide +kernel
private theorem p9b : CellCommon.checkRange 2 5 p9 = true := by decide +kernel
private theorem p9c : CellCommon.checkRange 5 9 p9 = true := by decide +kernel
private theorem p9d : CellCommon.checkRange 9 15 p9 = true := by decide +kernel
private theorem p9e : CellCommon.checkRange 15 26 p9 = true := by decide +kernel
theorem blk9_ok_25_16 : checkBlockStep fullLow 25 16 9 (valT_25_16 9) (valT_25_16 10) = true :=
  blkOfCuts5 (p := p9) (n := 26) (by decide) p9a p9b p9c p9d p9e

private def p10 := checkRowStep fullLow 16 10 25 (valT_25_16 10) (valT_25_16 11)
private theorem p10a : CellCommon.checkRange 0 2 p10 = true := by decide +kernel
private theorem p10b : CellCommon.checkRange 2 5 p10 = true := by decide +kernel
private theorem p10c : CellCommon.checkRange 5 9 p10 = true := by decide +kernel
private theorem p10d : CellCommon.checkRange 9 15 p10 = true := by decide +kernel
private theorem p10e : CellCommon.checkRange 15 26 p10 = true := by decide +kernel
theorem blk10_ok_25_16 : checkBlockStep fullLow 25 16 10 (valT_25_16 10) (valT_25_16 11) = true :=
  blkOfCuts5 (p := p10) (n := 26) (by decide) p10a p10b p10c p10d p10e

#print axioms blk8_ok_25_16
#print axioms blk9_ok_25_16
#print axioms blk10_ok_25_16
end Uniform2754.ChainDetailed.Product
