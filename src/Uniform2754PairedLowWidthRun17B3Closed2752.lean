import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B4.result
def raw := stage Profile17B7.data 17 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "2E-*`)TJ>RF4p0x#`!U<8oaepkF_SdEicG17QlQHbN+}t0laRfD%W#Ut>QFL*{94;6fVfwVB{x`R6rH$1Hj=^ECgtC)Ybd_FAWiVNhB>KU0kAmS4S)JYoyQN$0P0bh{z64)J8By&Jl3s2Cqu2)nZprVsWFxPXd`j1#)3S1=(+7GQo9VR&;<6O!z!|;*Th>&NQM%L%n1tb5%gmw?un&Gtj")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(17+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 17 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 3 = true := by decide +kernel
#print axioms fits5
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits5 fits8)))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B3
