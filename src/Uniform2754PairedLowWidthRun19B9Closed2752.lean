import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B10.result
def raw := trimStage Profile28B9.data 19 8 9 source
def mask : Nat := (eval% MaskColumns.widthMask "AMVM1e8`q^DvUv_?QrATs-yMkxVTu2Ei@d5We5x%gn#lhZo#h5*=G%c5m6!yf5J1~a2tmwqC%1Rr;3|+%1mcc}||v=fNaBvVQ%wh2V6b#pE(}0<@wHH$Cq;YeL|WSgr<W9l<+0p`V+D_Cu(52#8^tXc<uyDI(Y`g$Ou*ci#LMb=UgO;h")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(19+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 19 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 4 = true := by decide +kernel
#print axioms fits2
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 fits6))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B9
