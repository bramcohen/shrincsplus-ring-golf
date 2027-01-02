import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B5.result
def raw := trimStage Profile17B7.data 9 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "1X*`sfa5DT-`Js9v8NVI;{G**mXhve0%!}IUS2iyAO05}Rgfu((eBx=`Dje6&gA1*u1-$g$WzzhoTrVt5p|gRuoR0d>HXbo4NE@g-uZ{N1B3d)1}ab?U<r6v9zXAvj7+_&e)tK}ZF=PfVtqo*6#dp!fCiz*JULaVb<~%-m;sQCc{`bh6IrLdZb6TwGtHqB%M%7-gv)gNO>5kK*(3)ERqfS4gaV4MpkW^*e1")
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B4
