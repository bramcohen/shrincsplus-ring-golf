import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B6.result
def raw := trimStage Profile17B7.data 15 8 5 source
def mask : Nat := (eval% MaskColumns.widthMask "2eQIgkpi!&{`3NA(#J!T4_;~__c5ZmlZ`bj7L#|6(y7}}AW*Zj1YaY#@Qpj~`ci7<sGU`67j+ud!;K6Mao2QM)5uQjbm^{ip8%mJ>07aJ;VPEYTF}@m22(O4M2ywEH!HBp(h~@=eN!(oG1Eb3IR1NXwixvJcZ|H8W`uG9H;WYUD&uQxGZ!Ti?}b1W_SB0IL~f~8qA&k>9M1")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(15+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 15 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 2 = true := by decide +kernel
#print axioms fits1
theorem fits3 : MaskColumns.fitsSlice mask raw 3 2 = true := by decide +kernel
#print axioms fits3
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits3 fits5)))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B5
