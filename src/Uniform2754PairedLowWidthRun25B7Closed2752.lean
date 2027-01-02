import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun25B8.result
def raw := trimStage Profile28B7.data 25 8 7 source
def mask : Nat := (eval% MaskColumns.widthMask "kAvQ|n@~5jD9Y&M-tWrr`PG%;Gt$>&CXW%5Q7KlrE-#^KYZ#eZCo8P;w1L(R?UjAvw)$4&`t3~e-RJ^UmMUAnXB1s_C27LKijQZ9!(>D&}B%`T*D|SWFmn~Aa+Mn?3B;9+cZ1;l0_-!(DL|&{omACjEodkLUhN;EJ`X0gh2)>%ph%K29qERlW++l{CRRQM(YnZOa#_F|X|-brN#)sUnbG`>EU+27$D")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 25
def result := layer 25 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(25+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 25 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 fits6))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B7
