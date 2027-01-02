import ProductScalar24_32Cuts2752Table

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

private def p0 := checkRowStep fullLow 32 0 24 (valT_24_32 0) (valT_24_32 1)
private theorem p0a : CellCommon.checkRange 0 2 p0 = true := by decide +kernel
private theorem p0b : CellCommon.checkRange 2 5 p0 = true := by decide +kernel
private theorem p0c : CellCommon.checkRange 5 9 p0 = true := by decide +kernel
private theorem p0d : CellCommon.checkRange 9 15 p0 = true := by decide +kernel
private theorem p0e : CellCommon.checkRange 15 25 p0 = true := by decide +kernel
theorem blk0_ok_24_32 : checkBlockStep fullLow 24 32 0 (valT_24_32 0) (valT_24_32 1) = true :=
  blkOfCuts5 (p := p0) (n := 25) (by decide) p0a p0b p0c p0d p0e

private def p1 := checkRowStep fullLow 32 1 24 (valT_24_32 1) (valT_24_32 2)
private theorem p1a : CellCommon.checkRange 0 2 p1 = true := by decide +kernel
private theorem p1b : CellCommon.checkRange 2 5 p1 = true := by decide +kernel
private theorem p1c : CellCommon.checkRange 5 9 p1 = true := by decide +kernel
private theorem p1d : CellCommon.checkRange 9 15 p1 = true := by decide +kernel
private theorem p1e : CellCommon.checkRange 15 25 p1 = true := by decide +kernel
theorem blk1_ok_24_32 : checkBlockStep fullLow 24 32 1 (valT_24_32 1) (valT_24_32 2) = true :=
  blkOfCuts5 (p := p1) (n := 25) (by decide) p1a p1b p1c p1d p1e

private def p2 := checkRowStep fullLow 32 2 24 (valT_24_32 2) (valT_24_32 3)
private theorem p2a : CellCommon.checkRange 0 2 p2 = true := by decide +kernel
private theorem p2b : CellCommon.checkRange 2 5 p2 = true := by decide +kernel
private theorem p2c : CellCommon.checkRange 5 9 p2 = true := by decide +kernel
private theorem p2d : CellCommon.checkRange 9 15 p2 = true := by decide +kernel
private theorem p2e : CellCommon.checkRange 15 25 p2 = true := by decide +kernel
theorem blk2_ok_24_32 : checkBlockStep fullLow 24 32 2 (valT_24_32 2) (valT_24_32 3) = true :=
  blkOfCuts5 (p := p2) (n := 25) (by decide) p2a p2b p2c p2d p2e

private def p3 := checkRowStep fullLow 32 3 24 (valT_24_32 3) (valT_24_32 4)
private theorem p3a : CellCommon.checkRange 0 2 p3 = true := by decide +kernel
private theorem p3b : CellCommon.checkRange 2 5 p3 = true := by decide +kernel
private theorem p3c : CellCommon.checkRange 5 9 p3 = true := by decide +kernel
private theorem p3d : CellCommon.checkRange 9 15 p3 = true := by decide +kernel
private theorem p3e : CellCommon.checkRange 15 25 p3 = true := by decide +kernel
theorem blk3_ok_24_32 : checkBlockStep fullLow 24 32 3 (valT_24_32 3) (valT_24_32 4) = true :=
  blkOfCuts5 (p := p3) (n := 25) (by decide) p3a p3b p3c p3d p3e

#print axioms blk0_ok_24_32
#print axioms blk1_ok_24_32
#print axioms blk2_ok_24_32
#print axioms blk3_ok_24_32
end Uniform2754.ChainDetailed.Product
