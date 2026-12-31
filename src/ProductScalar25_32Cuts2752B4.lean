import ProductScalar25_32Cuts2752Table

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

private def part4_25_32 := checkRowStep fullLow 32 4 25 (valT_25_32 4) (valT_25_32 5)
private theorem part4_25_32at0 : CellCommon.checkRange 0 2 part4_25_32 = true := by decide +kernel
private theorem part4_25_32at2 : CellCommon.checkRange 2 5 part4_25_32 = true := by decide +kernel
private theorem part4_25_32at5 : CellCommon.checkRange 5 9 part4_25_32 = true := by decide +kernel
private theorem part4_25_32at9 : CellCommon.checkRange 9 15 part4_25_32 = true := by decide +kernel
private theorem part4_25_32at15 : CellCommon.checkRange 15 26 part4_25_32 = true := by decide +kernel
theorem blk4_ok_25_32 :
    checkBlockStep fullLow 25 32 4 (valT_25_32 4) (valT_25_32 5) = true :=
  scalarAllOfRange (p := part4_25_32) (n := 26)
    (CellCommon.checkRange_of_cuts (p := part4_25_32) [2, 5, 9, 15, 26] 0 (by decide)
      ⟨part4_25_32at0, part4_25_32at2, part4_25_32at5, part4_25_32at9, part4_25_32at15, trivial⟩)

private def part5_25_32 := checkRowStep fullLow 32 5 25 (valT_25_32 5) (valT_25_32 6)
private theorem part5_25_32at0 : CellCommon.checkRange 0 2 part5_25_32 = true := by decide +kernel
private theorem part5_25_32at2 : CellCommon.checkRange 2 5 part5_25_32 = true := by decide +kernel
private theorem part5_25_32at5 : CellCommon.checkRange 5 9 part5_25_32 = true := by decide +kernel
private theorem part5_25_32at9 : CellCommon.checkRange 9 15 part5_25_32 = true := by decide +kernel
private theorem part5_25_32at15 : CellCommon.checkRange 15 26 part5_25_32 = true := by decide +kernel
theorem blk5_ok_25_32 :
    checkBlockStep fullLow 25 32 5 (valT_25_32 5) (valT_25_32 6) = true :=
  scalarAllOfRange (p := part5_25_32) (n := 26)
    (CellCommon.checkRange_of_cuts (p := part5_25_32) [2, 5, 9, 15, 26] 0 (by decide)
      ⟨part5_25_32at0, part5_25_32at2, part5_25_32at5, part5_25_32at9, part5_25_32at15, trivial⟩)

private def part6_25_32 := checkRowStep fullLow 32 6 25 (valT_25_32 6) (valT_25_32 7)
private theorem part6_25_32at0 : CellCommon.checkRange 0 2 part6_25_32 = true := by decide +kernel
private theorem part6_25_32at2 : CellCommon.checkRange 2 5 part6_25_32 = true := by decide +kernel
private theorem part6_25_32at5 : CellCommon.checkRange 5 9 part6_25_32 = true := by decide +kernel
private theorem part6_25_32at9 : CellCommon.checkRange 9 15 part6_25_32 = true := by decide +kernel
private theorem part6_25_32at15 : CellCommon.checkRange 15 26 part6_25_32 = true := by decide +kernel
theorem blk6_ok_25_32 :
    checkBlockStep fullLow 25 32 6 (valT_25_32 6) (valT_25_32 7) = true :=
  scalarAllOfRange (p := part6_25_32) (n := 26)
    (CellCommon.checkRange_of_cuts (p := part6_25_32) [2, 5, 9, 15, 26] 0 (by decide)
      ⟨part6_25_32at0, part6_25_32at2, part6_25_32at5, part6_25_32at9, part6_25_32at15, trivial⟩)

private def part7_25_32 := checkRowStep fullLow 32 7 25 (valT_25_32 7) (valT_25_32 8)
private theorem part7_25_32at0 : CellCommon.checkRange 0 2 part7_25_32 = true := by decide +kernel
private theorem part7_25_32at2 : CellCommon.checkRange 2 5 part7_25_32 = true := by decide +kernel
private theorem part7_25_32at5 : CellCommon.checkRange 5 9 part7_25_32 = true := by decide +kernel
private theorem part7_25_32at9 : CellCommon.checkRange 9 15 part7_25_32 = true := by decide +kernel
private theorem part7_25_32at15 : CellCommon.checkRange 15 26 part7_25_32 = true := by decide +kernel
theorem blk7_ok_25_32 :
    checkBlockStep fullLow 25 32 7 (valT_25_32 7) (valT_25_32 8) = true :=
  scalarAllOfRange (p := part7_25_32) (n := 26)
    (CellCommon.checkRange_of_cuts (p := part7_25_32) [2, 5, 9, 15, 26] 0 (by decide)
      ⟨part7_25_32at0, part7_25_32at2, part7_25_32at5, part7_25_32at9, part7_25_32at15, trivial⟩)

#print axioms part4_25_32at0
#print axioms part4_25_32at2
#print axioms part4_25_32at5
#print axioms part4_25_32at9
#print axioms part4_25_32at15
#print axioms blk4_ok_25_32
#print axioms part5_25_32at0
#print axioms part5_25_32at2
#print axioms part5_25_32at5
#print axioms part5_25_32at9
#print axioms part5_25_32at15
#print axioms blk5_ok_25_32
#print axioms part6_25_32at0
#print axioms part6_25_32at2
#print axioms part6_25_32at5
#print axioms part6_25_32at9
#print axioms part6_25_32at15
#print axioms blk6_ok_25_32
#print axioms part7_25_32at0
#print axioms part7_25_32at2
#print axioms part7_25_32at5
#print axioms part7_25_32at9
#print axioms part7_25_32at15
#print axioms blk7_ok_25_32
end Uniform2754.ChainDetailed.Product
