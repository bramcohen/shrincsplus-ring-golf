import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B7.result
def raw := trimStage Profile28B7.data 23 8 6 source
def mask : Nat := (eval% MaskColumns.widthMask "3n`+=ncbCgw1IWIX^cuWGu`~!uA(Mqf?=iDn>9BB1E~K@>7:rm+QnDB<&SMOio5qrUd;BhwluOfxhp:5!Ke&2wcwp86Sz&4JLhURN(6wLTTR8YE>lQ;5Jd2%k)3(T3:}$mElo@vV?chzy0mBEY=F~bVnI#*_>uiCYW113Dl_%o}!S)wMy0Gp*VQIdNOyne)TS9|FeQ5>TeoBpQycSz2zX73);?hF4eLV2Z5jHv%")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(23+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 23 raw enormous = true :=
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
theorem fits6 : MaskColumns.fitsSlice mask raw 6 2 = true := by decide +kernel
#print axioms fits6
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 (MaskColumns.appendFits fits6 fits8)))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B6
