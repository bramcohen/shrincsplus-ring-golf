import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B6.result
def raw := trimStage Profile17B7.data 9 8 5 source
def mask : Nat := (eval% MaskColumns.widthMask "RvZb(?qo2w`Op@aTF$>d}w9h?Or>Xn%fGWcD7YUpNce6Y>N1w0OnIGR#PI5-(rDE|f1oZ0#3vMrowYS8cEYegH`SGWRm9Cc0wn4p1Gq*jVUX{je0I(;gL|M~Lyz1z}@>X6IjoQ5x(fEA7?O7MFR9)V+a<FCgR4=0W~pD6VLi?+zQ#B@yT1@k")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(9+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 9 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 7 = true := by decide +kernel
#print axioms fits2
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits2)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B5
