import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B5.result
def raw := trimStage Profile28B7.data 19 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "5B(jok|%dJdX8;Y`+MbRTUHHhkt(?d>x)m~9Y&$YGxZde)isFVYv#uZPdB$Kd(ew^Lh3)chj=pYvFxbnh#kR&UtOJU`PH|5_nUU(e+=+8`1tO)AO?-4M>UQ-`3P&t@U((^4g^Pm|W-bo~@&RoHG}TBUV}7|<4@Q#k65ZQSbjy%W=|n)_W7Q2|Do<>J|L<|#4*Vvz_35e8sBiz#N)KB-r3pBAP{kWy7r(NKI?>lB7zQwYM0s@g|v*FO34ms=!G6|%CfL7cxj9oVC+4d3}$_{P6qaV;nN!7EJ4Us8V-TlMa*=Q)_5uVbAw~1uxX66y<MWcER&?A")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(19+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 19 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B4
