import Uniform2752FinalPProductCell12_16Defs
import ShrinkStepRange2752
import Uniform2752FinalPProductCellCompact

/-! Shrink2752.md, Fuse packed comparisons and current well-formedness. -/
namespace Uniform2754.ChainDetailed.Product.Cell12_16.JointProbe
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.CellCommon.Sparse
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev PW4 : ℕ → Bool := (quickWellFormedAt 12 stateBankCell 4 bank4_12_16)
private abbrev SW4 (a b : ℕ) : Prop := checkRange a b PW4 = true
private theorem sW4_0 : SW4 0 100 := by decide +kernel
private theorem sW4_1 : SW4 100 200 := by decide +kernel
private theorem sW4_2 : SW4 200 300 := by decide +kernel
private theorem sW4_3 : SW4 300 400 := by decide +kernel
private theorem sW4_4 : SW4 400 500 := by decide +kernel
private theorem sW4_5 : SW4 500 600 := by decide +kernel
private theorem sW4_6 : SW4 600 700 := by decide +kernel
private theorem sW4_7 : SW4 700 800 := by decide +kernel
private theorem sW4_8 : SW4 800 900 := by decide +kernel
private theorem sW4_9 : SW4 900 1000 := by decide +kernel
private theorem sW4_10 : SW4 1000 1100 := by decide +kernel
private theorem sW4_11 : SW4 1100 1200 := by decide +kernel
private theorem sW4_12 : SW4 1200 1300 := by decide +kernel
private theorem sW4_13 : SW4 1300 1400 := by decide +kernel
private theorem sW4_14 : SW4 1400 1500 := by decide +kernel
private theorem sW4_15 : SW4 1500 1600 := by decide +kernel
private theorem sW4_16 : SW4 1600 1700 := by decide +kernel
private theorem sW4_17 : SW4 1700 1800 := by decide +kernel
private theorem sW4_18 : SW4 1800 1900 := by decide +kernel
private theorem sW4_19 : SW4 1900 2000 := by decide +kernel
private theorem sW4_20 : SW4 2000 2002 := by decide +kernel
theorem wf_ok_4 : checkRange 0 2002 (checkWellFormedAt 12 stateBankCell 4 bank4_12_16) = true :=
  unpackRange 12 stateBankCell 4 bank4_12_16 2002 $
  checkRange_of_cuts (p := PW4) [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1300, 1400, 1500, 1600, 1700, 1800, 1900, 2000, 2002] 0 (by decide)
    ⟨sW4_0, sW4_1, sW4_2, sW4_3, sW4_4, sW4_5, sW4_6, sW4_7, sW4_8, sW4_9, sW4_10, sW4_11, sW4_12, sW4_13, sW4_14, sW4_15, sW4_16, sW4_17, sW4_18, sW4_19, sW4_20, trivial⟩

#print axioms sW4_0
#print axioms sW4_1
#print axioms sW4_2
#print axioms sW4_3
#print axioms sW4_4
#print axioms sW4_5
#print axioms sW4_6
#print axioms sW4_7
#print axioms sW4_8
#print axioms sW4_9
#print axioms sW4_10
#print axioms sW4_11
#print axioms sW4_12
#print axioms sW4_13
#print axioms sW4_14
#print axioms sW4_15
#print axioms sW4_16
#print axioms sW4_17
#print axioms sW4_18
#print axioms sW4_19
#print axioms sW4_20
#print axioms wf_ok_4
end Uniform2754.ChainDetailed.Product.Cell12_16.JointProbe
