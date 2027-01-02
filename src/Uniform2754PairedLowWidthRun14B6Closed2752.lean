import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun14B7.result
def raw := trimStage Profile17B7.data 14 8 6 source
def mask : Nat := (eval% MaskColumns.widthMask "Kdp%H<mvQz!hl#:5xodEo^KA_PyxCdC9wFCTAKHNAZ*61$u)++1%7TiREQ(+c;W2H&@@5QOViG+Xvi)yA@P`J2bR|p3`=s*S5O^4@AP#@*MSeD`m#b08?OThQDeCbHDuA&h&=og_>n+BeE^gER6=c6O#YwUk%*{")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 14
def result := layer 14 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(14+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 14 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 2 = true := by decide +kernel
#print axioms fits1
theorem fits3 : MaskColumns.fitsSlice mask raw 3 3 = true := by decide +kernel
#print axioms fits3
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits3 fits6)))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B6
