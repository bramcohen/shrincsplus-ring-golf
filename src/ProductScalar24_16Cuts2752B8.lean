import ProductScalar24_16Cuts2752Table

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

private def part8_24_16 := checkRowStep fullLow 16 8 24 (valT_24_16 8) (valT_24_16 9)
private theorem part8_24_16at0 : CellCommon.checkRange 0 2 part8_24_16 = true := by decide +kernel
private theorem part8_24_16at2 : CellCommon.checkRange 2 5 part8_24_16 = true := by decide +kernel
private theorem part8_24_16at5 : CellCommon.checkRange 5 9 part8_24_16 = true := by decide +kernel
private theorem part8_24_16at9 : CellCommon.checkRange 9 15 part8_24_16 = true := by decide +kernel
private theorem part8_24_16at15 : CellCommon.checkRange 15 25 part8_24_16 = true := by decide +kernel
theorem blk8_ok_24_16 :
    checkBlockStep fullLow 24 16 8 (valT_24_16 8) (valT_24_16 9) = true :=
  scalarAllOfRange (p := part8_24_16) (n := 25)
    (CellCommon.checkRange_of_cuts (p := part8_24_16) [2, 5, 9, 15, 25] 0 (by decide)
      ⟨part8_24_16at0, part8_24_16at2, part8_24_16at5, part8_24_16at9, part8_24_16at15, trivial⟩)

private def part9_24_16 := checkRowStep fullLow 16 9 24 (valT_24_16 9) (valT_24_16 10)
private theorem part9_24_16at0 : CellCommon.checkRange 0 2 part9_24_16 = true := by decide +kernel
private theorem part9_24_16at2 : CellCommon.checkRange 2 5 part9_24_16 = true := by decide +kernel
private theorem part9_24_16at5 : CellCommon.checkRange 5 9 part9_24_16 = true := by decide +kernel
private theorem part9_24_16at9 : CellCommon.checkRange 9 15 part9_24_16 = true := by decide +kernel
private theorem part9_24_16at15 : CellCommon.checkRange 15 25 part9_24_16 = true := by decide +kernel
theorem blk9_ok_24_16 :
    checkBlockStep fullLow 24 16 9 (valT_24_16 9) (valT_24_16 10) = true :=
  scalarAllOfRange (p := part9_24_16) (n := 25)
    (CellCommon.checkRange_of_cuts (p := part9_24_16) [2, 5, 9, 15, 25] 0 (by decide)
      ⟨part9_24_16at0, part9_24_16at2, part9_24_16at5, part9_24_16at9, part9_24_16at15, trivial⟩)

private def part10_24_16 := checkRowStep fullLow 16 10 24 (valT_24_16 10) (valT_24_16 11)
private theorem part10_24_16at0 : CellCommon.checkRange 0 2 part10_24_16 = true := by decide +kernel
private theorem part10_24_16at2 : CellCommon.checkRange 2 5 part10_24_16 = true := by decide +kernel
private theorem part10_24_16at5 : CellCommon.checkRange 5 9 part10_24_16 = true := by decide +kernel
private theorem part10_24_16at9 : CellCommon.checkRange 9 15 part10_24_16 = true := by decide +kernel
private theorem part10_24_16at15 : CellCommon.checkRange 15 25 part10_24_16 = true := by decide +kernel
theorem blk10_ok_24_16 :
    checkBlockStep fullLow 24 16 10 (valT_24_16 10) (valT_24_16 11) = true :=
  scalarAllOfRange (p := part10_24_16) (n := 25)
    (CellCommon.checkRange_of_cuts (p := part10_24_16) [2, 5, 9, 15, 25] 0 (by decide)
      ⟨part10_24_16at0, part10_24_16at2, part10_24_16at5, part10_24_16at9, part10_24_16at15, trivial⟩)

#print axioms part8_24_16at0
#print axioms part8_24_16at2
#print axioms part8_24_16at5
#print axioms part8_24_16at9
#print axioms part8_24_16at15
#print axioms blk8_ok_24_16
#print axioms part9_24_16at0
#print axioms part9_24_16at2
#print axioms part9_24_16at5
#print axioms part9_24_16at9
#print axioms part9_24_16at15
#print axioms blk9_ok_24_16
#print axioms part10_24_16at0
#print axioms part10_24_16at2
#print axioms part10_24_16at5
#print axioms part10_24_16at9
#print axioms part10_24_16at15
#print axioms blk10_ok_24_16
end Uniform2754.ChainDetailed.Product
