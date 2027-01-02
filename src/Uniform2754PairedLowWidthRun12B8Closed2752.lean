import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun12B9.result
def raw := trimStage Profile17B9.data 12 8 8 source
def mask : Nat := (eval% MaskColumns.widthMask "2Xp1sz%5Agwrmqr>94G&9G?q)I3V@(jk8yQg4Y>aaj?R%h_&=YM|nfhzuX7~n2s{:0p}o6QTx>V$xi{Ud3yR!zZNR6|^iwB~bkb}ec;gX>s39Utr4jZ}YdJ0iTRPdf58so")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(12+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 12 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits3)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B8
