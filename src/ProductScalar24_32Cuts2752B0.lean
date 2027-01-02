import ProductScalar24_32Cuts2752Table

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

private def part0_24_32 := checkRowStep fullLow 32 0 24 (valT_24_32 0) (valT_24_32 1)
private theorem part0_24_32at0 : CellCommon.checkRange 0 2 part0_24_32 = true := by decide +kernel
private theorem part0_24_32at2 : CellCommon.checkRange 2 5 part0_24_32 = true := by decide +kernel
private theorem part0_24_32at5 : CellCommon.checkRange 5 9 part0_24_32 = true := by decide +kernel
private theorem part0_24_32at9 : CellCommon.checkRange 9 15 part0_24_32 = true := by decide +kernel
private theorem part0_24_32at15 : CellCommon.checkRange 15 25 part0_24_32 = true := by decide +kernel
theorem blk0_ok_24_32 :
    checkBlockStep fullLow 24 32 0 (valT_24_32 0) (valT_24_32 1) = true :=
  scalarAllOfRange (p := part0_24_32) (n := 25)
    (CellCommon.checkRange_of_cuts (p := part0_24_32) [2, 5, 9, 15, 25] 0 (by decide)
      ⟨part0_24_32at0, part0_24_32at2, part0_24_32at5, part0_24_32at9, part0_24_32at15, trivial⟩)

private def part1_24_32 := checkRowStep fullLow 32 1 24 (valT_24_32 1) (valT_24_32 2)
private theorem part1_24_32at0 : CellCommon.checkRange 0 2 part1_24_32 = true := by decide +kernel
private theorem part1_24_32at2 : CellCommon.checkRange 2 5 part1_24_32 = true := by decide +kernel
private theorem part1_24_32at5 : CellCommon.checkRange 5 9 part1_24_32 = true := by decide +kernel
private theorem part1_24_32at9 : CellCommon.checkRange 9 15 part1_24_32 = true := by decide +kernel
private theorem part1_24_32at15 : CellCommon.checkRange 15 25 part1_24_32 = true := by decide +kernel
theorem blk1_ok_24_32 :
    checkBlockStep fullLow 24 32 1 (valT_24_32 1) (valT_24_32 2) = true :=
  scalarAllOfRange (p := part1_24_32) (n := 25)
    (CellCommon.checkRange_of_cuts (p := part1_24_32) [2, 5, 9, 15, 25] 0 (by decide)
      ⟨part1_24_32at0, part1_24_32at2, part1_24_32at5, part1_24_32at9, part1_24_32at15, trivial⟩)

private def part2_24_32 := checkRowStep fullLow 32 2 24 (valT_24_32 2) (valT_24_32 3)
private theorem part2_24_32at0 : CellCommon.checkRange 0 2 part2_24_32 = true := by decide +kernel
private theorem part2_24_32at2 : CellCommon.checkRange 2 5 part2_24_32 = true := by decide +kernel
private theorem part2_24_32at5 : CellCommon.checkRange 5 9 part2_24_32 = true := by decide +kernel
private theorem part2_24_32at9 : CellCommon.checkRange 9 15 part2_24_32 = true := by decide +kernel
private theorem part2_24_32at15 : CellCommon.checkRange 15 25 part2_24_32 = true := by decide +kernel
theorem blk2_ok_24_32 :
    checkBlockStep fullLow 24 32 2 (valT_24_32 2) (valT_24_32 3) = true :=
  scalarAllOfRange (p := part2_24_32) (n := 25)
    (CellCommon.checkRange_of_cuts (p := part2_24_32) [2, 5, 9, 15, 25] 0 (by decide)
      ⟨part2_24_32at0, part2_24_32at2, part2_24_32at5, part2_24_32at9, part2_24_32at15, trivial⟩)

private def part3_24_32 := checkRowStep fullLow 32 3 24 (valT_24_32 3) (valT_24_32 4)
private theorem part3_24_32at0 : CellCommon.checkRange 0 2 part3_24_32 = true := by decide +kernel
private theorem part3_24_32at2 : CellCommon.checkRange 2 5 part3_24_32 = true := by decide +kernel
private theorem part3_24_32at5 : CellCommon.checkRange 5 9 part3_24_32 = true := by decide +kernel
private theorem part3_24_32at9 : CellCommon.checkRange 9 15 part3_24_32 = true := by decide +kernel
private theorem part3_24_32at15 : CellCommon.checkRange 15 25 part3_24_32 = true := by decide +kernel
theorem blk3_ok_24_32 :
    checkBlockStep fullLow 24 32 3 (valT_24_32 3) (valT_24_32 4) = true :=
  scalarAllOfRange (p := part3_24_32) (n := 25)
    (CellCommon.checkRange_of_cuts (p := part3_24_32) [2, 5, 9, 15, 25] 0 (by decide)
      ⟨part3_24_32at0, part3_24_32at2, part3_24_32at5, part3_24_32at9, part3_24_32at15, trivial⟩)

#print axioms part0_24_32at0
#print axioms part0_24_32at2
#print axioms part0_24_32at5
#print axioms part0_24_32at9
#print axioms part0_24_32at15
#print axioms blk0_ok_24_32
#print axioms part1_24_32at0
#print axioms part1_24_32at2
#print axioms part1_24_32at5
#print axioms part1_24_32at9
#print axioms part1_24_32at15
#print axioms blk1_ok_24_32
#print axioms part2_24_32at0
#print axioms part2_24_32at2
#print axioms part2_24_32at5
#print axioms part2_24_32at9
#print axioms part2_24_32at15
#print axioms blk2_ok_24_32
#print axioms part3_24_32at0
#print axioms part3_24_32at2
#print axioms part3_24_32at5
#print axioms part3_24_32at9
#print axioms part3_24_32at15
#print axioms blk3_ok_24_32
end Uniform2754.ChainDetailed.Product
