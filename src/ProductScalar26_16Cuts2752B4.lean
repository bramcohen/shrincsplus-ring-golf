import ProductScalar26_16Cuts2752Table

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

private def part4_26_16 := checkRowStep fullLow 16 4 26 (valT_26_16 4) (valT_26_16 5)
private theorem part4_26_16at0 : CellCommon.checkRange 0 2 part4_26_16 = true := by decide +kernel
private theorem part4_26_16at2 : CellCommon.checkRange 2 5 part4_26_16 = true := by decide +kernel
private theorem part4_26_16at5 : CellCommon.checkRange 5 9 part4_26_16 = true := by decide +kernel
private theorem part4_26_16at9 : CellCommon.checkRange 9 15 part4_26_16 = true := by decide +kernel
private theorem part4_26_16at15 : CellCommon.checkRange 15 27 part4_26_16 = true := by decide +kernel
theorem blk4_ok_26_16 :
    checkBlockStep fullLow 26 16 4 (valT_26_16 4) (valT_26_16 5) = true :=
  scalarAllOfRange (p := part4_26_16) (n := 27)
    (CellCommon.checkRange_of_cuts (p := part4_26_16) [2, 5, 9, 15, 27] 0 (by decide)
      ⟨part4_26_16at0, part4_26_16at2, part4_26_16at5, part4_26_16at9, part4_26_16at15, trivial⟩)

private def part5_26_16 := checkRowStep fullLow 16 5 26 (valT_26_16 5) (valT_26_16 6)
private theorem part5_26_16at0 : CellCommon.checkRange 0 2 part5_26_16 = true := by decide +kernel
private theorem part5_26_16at2 : CellCommon.checkRange 2 5 part5_26_16 = true := by decide +kernel
private theorem part5_26_16at5 : CellCommon.checkRange 5 9 part5_26_16 = true := by decide +kernel
private theorem part5_26_16at9 : CellCommon.checkRange 9 15 part5_26_16 = true := by decide +kernel
private theorem part5_26_16at15 : CellCommon.checkRange 15 27 part5_26_16 = true := by decide +kernel
theorem blk5_ok_26_16 :
    checkBlockStep fullLow 26 16 5 (valT_26_16 5) (valT_26_16 6) = true :=
  scalarAllOfRange (p := part5_26_16) (n := 27)
    (CellCommon.checkRange_of_cuts (p := part5_26_16) [2, 5, 9, 15, 27] 0 (by decide)
      ⟨part5_26_16at0, part5_26_16at2, part5_26_16at5, part5_26_16at9, part5_26_16at15, trivial⟩)

private def part6_26_16 := checkRowStep fullLow 16 6 26 (valT_26_16 6) (valT_26_16 7)
private theorem part6_26_16at0 : CellCommon.checkRange 0 2 part6_26_16 = true := by decide +kernel
private theorem part6_26_16at2 : CellCommon.checkRange 2 5 part6_26_16 = true := by decide +kernel
private theorem part6_26_16at5 : CellCommon.checkRange 5 9 part6_26_16 = true := by decide +kernel
private theorem part6_26_16at9 : CellCommon.checkRange 9 15 part6_26_16 = true := by decide +kernel
private theorem part6_26_16at15 : CellCommon.checkRange 15 27 part6_26_16 = true := by decide +kernel
theorem blk6_ok_26_16 :
    checkBlockStep fullLow 26 16 6 (valT_26_16 6) (valT_26_16 7) = true :=
  scalarAllOfRange (p := part6_26_16) (n := 27)
    (CellCommon.checkRange_of_cuts (p := part6_26_16) [2, 5, 9, 15, 27] 0 (by decide)
      ⟨part6_26_16at0, part6_26_16at2, part6_26_16at5, part6_26_16at9, part6_26_16at15, trivial⟩)

private def part7_26_16 := checkRowStep fullLow 16 7 26 (valT_26_16 7) (valT_26_16 8)
private theorem part7_26_16at0 : CellCommon.checkRange 0 2 part7_26_16 = true := by decide +kernel
private theorem part7_26_16at2 : CellCommon.checkRange 2 5 part7_26_16 = true := by decide +kernel
private theorem part7_26_16at5 : CellCommon.checkRange 5 9 part7_26_16 = true := by decide +kernel
private theorem part7_26_16at9 : CellCommon.checkRange 9 15 part7_26_16 = true := by decide +kernel
private theorem part7_26_16at15 : CellCommon.checkRange 15 27 part7_26_16 = true := by decide +kernel
theorem blk7_ok_26_16 :
    checkBlockStep fullLow 26 16 7 (valT_26_16 7) (valT_26_16 8) = true :=
  scalarAllOfRange (p := part7_26_16) (n := 27)
    (CellCommon.checkRange_of_cuts (p := part7_26_16) [2, 5, 9, 15, 27] 0 (by decide)
      ⟨part7_26_16at0, part7_26_16at2, part7_26_16at5, part7_26_16at9, part7_26_16at15, trivial⟩)

#print axioms part4_26_16at0
#print axioms part4_26_16at2
#print axioms part4_26_16at5
#print axioms part4_26_16at9
#print axioms part4_26_16at15
#print axioms blk4_ok_26_16
#print axioms part5_26_16at0
#print axioms part5_26_16at2
#print axioms part5_26_16at5
#print axioms part5_26_16at9
#print axioms part5_26_16at15
#print axioms blk5_ok_26_16
#print axioms part6_26_16at0
#print axioms part6_26_16at2
#print axioms part6_26_16at5
#print axioms part6_26_16at9
#print axioms part6_26_16at15
#print axioms blk6_ok_26_16
#print axioms part7_26_16at0
#print axioms part7_26_16at2
#print axioms part7_26_16at5
#print axioms part7_26_16at9
#print axioms part7_26_16at15
#print axioms blk7_ok_26_16
end Uniform2754.ChainDetailed.Product
