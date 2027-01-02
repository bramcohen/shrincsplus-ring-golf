import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B4.result
def raw := trimStage Profile17B7.data 10 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "_%5yo!8HK!Q6(j@y`rnc1}W$ChwDt@6KeSZC#2&Ih;hO1)x-62oV_c%t+>F>cN%N|`cfLREXBa`1LB@2u2FuJX~Oq8(Kq7=xLuYr0v2~Fs-Zrc`h(+~%u8(D#K0w$sfuq`p3cHh-Xfc(5QSf>Ti;7*0pbGyTFglMVB@GL2O=$RKJ2`mv64J;|jfJ")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits3)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B3
