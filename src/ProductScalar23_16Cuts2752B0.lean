import ProductScalar23_16Cuts2752Table

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

private def part0_23_16 := checkRowStep fullLow 16 0 23 (valT_23_16 0) (valT_23_16 1)
private theorem part0_23_16at0 : CellCommon.checkRange 0 2 part0_23_16 = true := by decide +kernel
private theorem part0_23_16at2 : CellCommon.checkRange 2 5 part0_23_16 = true := by decide +kernel
private theorem part0_23_16at5 : CellCommon.checkRange 5 9 part0_23_16 = true := by decide +kernel
private theorem part0_23_16at9 : CellCommon.checkRange 9 15 part0_23_16 = true := by decide +kernel
private theorem part0_23_16at15 : CellCommon.checkRange 15 24 part0_23_16 = true := by decide +kernel
theorem blk0_ok_23_16 :
    checkBlockStep fullLow 23 16 0 (valT_23_16 0) (valT_23_16 1) = true :=
  scalarAllOfRange (p := part0_23_16) (n := 24)
    (CellCommon.checkRange_of_cuts (p := part0_23_16) [2, 5, 9, 15, 24] 0 (by decide)
      ⟨part0_23_16at0, part0_23_16at2, part0_23_16at5, part0_23_16at9, part0_23_16at15, trivial⟩)

private def part1_23_16 := checkRowStep fullLow 16 1 23 (valT_23_16 1) (valT_23_16 2)
private theorem part1_23_16at0 : CellCommon.checkRange 0 2 part1_23_16 = true := by decide +kernel
private theorem part1_23_16at2 : CellCommon.checkRange 2 5 part1_23_16 = true := by decide +kernel
private theorem part1_23_16at5 : CellCommon.checkRange 5 9 part1_23_16 = true := by decide +kernel
private theorem part1_23_16at9 : CellCommon.checkRange 9 15 part1_23_16 = true := by decide +kernel
private theorem part1_23_16at15 : CellCommon.checkRange 15 24 part1_23_16 = true := by decide +kernel
theorem blk1_ok_23_16 :
    checkBlockStep fullLow 23 16 1 (valT_23_16 1) (valT_23_16 2) = true :=
  scalarAllOfRange (p := part1_23_16) (n := 24)
    (CellCommon.checkRange_of_cuts (p := part1_23_16) [2, 5, 9, 15, 24] 0 (by decide)
      ⟨part1_23_16at0, part1_23_16at2, part1_23_16at5, part1_23_16at9, part1_23_16at15, trivial⟩)

private def part2_23_16 := checkRowStep fullLow 16 2 23 (valT_23_16 2) (valT_23_16 3)
private theorem part2_23_16at0 : CellCommon.checkRange 0 2 part2_23_16 = true := by decide +kernel
private theorem part2_23_16at2 : CellCommon.checkRange 2 5 part2_23_16 = true := by decide +kernel
private theorem part2_23_16at5 : CellCommon.checkRange 5 9 part2_23_16 = true := by decide +kernel
private theorem part2_23_16at9 : CellCommon.checkRange 9 15 part2_23_16 = true := by decide +kernel
private theorem part2_23_16at15 : CellCommon.checkRange 15 24 part2_23_16 = true := by decide +kernel
theorem blk2_ok_23_16 :
    checkBlockStep fullLow 23 16 2 (valT_23_16 2) (valT_23_16 3) = true :=
  scalarAllOfRange (p := part2_23_16) (n := 24)
    (CellCommon.checkRange_of_cuts (p := part2_23_16) [2, 5, 9, 15, 24] 0 (by decide)
      ⟨part2_23_16at0, part2_23_16at2, part2_23_16at5, part2_23_16at9, part2_23_16at15, trivial⟩)

private def part3_23_16 := checkRowStep fullLow 16 3 23 (valT_23_16 3) (valT_23_16 4)
private theorem part3_23_16at0 : CellCommon.checkRange 0 2 part3_23_16 = true := by decide +kernel
private theorem part3_23_16at2 : CellCommon.checkRange 2 5 part3_23_16 = true := by decide +kernel
private theorem part3_23_16at5 : CellCommon.checkRange 5 9 part3_23_16 = true := by decide +kernel
private theorem part3_23_16at9 : CellCommon.checkRange 9 15 part3_23_16 = true := by decide +kernel
private theorem part3_23_16at15 : CellCommon.checkRange 15 24 part3_23_16 = true := by decide +kernel
theorem blk3_ok_23_16 :
    checkBlockStep fullLow 23 16 3 (valT_23_16 3) (valT_23_16 4) = true :=
  scalarAllOfRange (p := part3_23_16) (n := 24)
    (CellCommon.checkRange_of_cuts (p := part3_23_16) [2, 5, 9, 15, 24] 0 (by decide)
      ⟨part3_23_16at0, part3_23_16at2, part3_23_16at5, part3_23_16at9, part3_23_16at15, trivial⟩)

#print axioms part0_23_16at0
#print axioms part0_23_16at2
#print axioms part0_23_16at5
#print axioms part0_23_16at9
#print axioms part0_23_16at15
#print axioms blk0_ok_23_16
#print axioms part1_23_16at0
#print axioms part1_23_16at2
#print axioms part1_23_16at5
#print axioms part1_23_16at9
#print axioms part1_23_16at15
#print axioms blk1_ok_23_16
#print axioms part2_23_16at0
#print axioms part2_23_16at2
#print axioms part2_23_16at5
#print axioms part2_23_16at9
#print axioms part2_23_16at15
#print axioms blk2_ok_23_16
#print axioms part3_23_16at0
#print axioms part3_23_16at2
#print axioms part3_23_16at5
#print axioms part3_23_16at9
#print axioms part3_23_16at15
#print axioms blk3_ok_23_16
end Uniform2754.ChainDetailed.Product
