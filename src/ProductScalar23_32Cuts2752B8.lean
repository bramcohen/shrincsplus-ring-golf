import ProductScalar23_32Cuts2752Table

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

private def part8_23_32 := checkRowStep fullLow 32 8 23 (valT_23_32 8) (valT_23_32 9)
private theorem part8_23_32at0 : CellCommon.checkRange 0 2 part8_23_32 = true := by decide +kernel
private theorem part8_23_32at2 : CellCommon.checkRange 2 5 part8_23_32 = true := by decide +kernel
private theorem part8_23_32at5 : CellCommon.checkRange 5 9 part8_23_32 = true := by decide +kernel
private theorem part8_23_32at9 : CellCommon.checkRange 9 15 part8_23_32 = true := by decide +kernel
private theorem part8_23_32at15 : CellCommon.checkRange 15 24 part8_23_32 = true := by decide +kernel
theorem blk8_ok_23_32 :
    checkBlockStep fullLow 23 32 8 (valT_23_32 8) (valT_23_32 9) = true :=
  scalarAllOfRange (p := part8_23_32) (n := 24)
    (CellCommon.checkRange_of_cuts (p := part8_23_32) [2, 5, 9, 15, 24] 0 (by decide)
      ⟨part8_23_32at0, part8_23_32at2, part8_23_32at5, part8_23_32at9, part8_23_32at15, trivial⟩)

private def part9_23_32 := checkRowStep fullLow 32 9 23 (valT_23_32 9) (valT_23_32 10)
private theorem part9_23_32at0 : CellCommon.checkRange 0 2 part9_23_32 = true := by decide +kernel
private theorem part9_23_32at2 : CellCommon.checkRange 2 5 part9_23_32 = true := by decide +kernel
private theorem part9_23_32at5 : CellCommon.checkRange 5 9 part9_23_32 = true := by decide +kernel
private theorem part9_23_32at9 : CellCommon.checkRange 9 15 part9_23_32 = true := by decide +kernel
private theorem part9_23_32at15 : CellCommon.checkRange 15 24 part9_23_32 = true := by decide +kernel
theorem blk9_ok_23_32 :
    checkBlockStep fullLow 23 32 9 (valT_23_32 9) (valT_23_32 10) = true :=
  scalarAllOfRange (p := part9_23_32) (n := 24)
    (CellCommon.checkRange_of_cuts (p := part9_23_32) [2, 5, 9, 15, 24] 0 (by decide)
      ⟨part9_23_32at0, part9_23_32at2, part9_23_32at5, part9_23_32at9, part9_23_32at15, trivial⟩)

private def part10_23_32 := checkRowStep fullLow 32 10 23 (valT_23_32 10) (valT_23_32 11)
private theorem part10_23_32at0 : CellCommon.checkRange 0 2 part10_23_32 = true := by decide +kernel
private theorem part10_23_32at2 : CellCommon.checkRange 2 5 part10_23_32 = true := by decide +kernel
private theorem part10_23_32at5 : CellCommon.checkRange 5 9 part10_23_32 = true := by decide +kernel
private theorem part10_23_32at9 : CellCommon.checkRange 9 15 part10_23_32 = true := by decide +kernel
private theorem part10_23_32at15 : CellCommon.checkRange 15 24 part10_23_32 = true := by decide +kernel
theorem blk10_ok_23_32 :
    checkBlockStep fullLow 23 32 10 (valT_23_32 10) (valT_23_32 11) = true :=
  scalarAllOfRange (p := part10_23_32) (n := 24)
    (CellCommon.checkRange_of_cuts (p := part10_23_32) [2, 5, 9, 15, 24] 0 (by decide)
      ⟨part10_23_32at0, part10_23_32at2, part10_23_32at5, part10_23_32at9, part10_23_32at15, trivial⟩)

#print axioms part8_23_32at0
#print axioms part8_23_32at2
#print axioms part8_23_32at5
#print axioms part8_23_32at9
#print axioms part8_23_32at15
#print axioms blk8_ok_23_32
#print axioms part9_23_32at0
#print axioms part9_23_32at2
#print axioms part9_23_32at5
#print axioms part9_23_32at9
#print axioms part9_23_32at15
#print axioms blk9_ok_23_32
#print axioms part10_23_32at0
#print axioms part10_23_32at2
#print axioms part10_23_32at5
#print axioms part10_23_32at9
#print axioms part10_23_32at15
#print axioms blk10_ok_23_32
end Uniform2754.ChainDetailed.Product
