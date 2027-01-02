import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B7.result
def raw := trimStage Profile17B7.data 11 8 6 source
def mask : Nat := (eval% MaskColumns.widthMask "5Oas`S6`0T-}j+X%ok#1bx(VMK!eZ-tsH?)msISBa?GQaJe?PMz?2FQ+WQsl?uD5;260d{^?77WtnbdbW+SW|3Z<m8?_R_koK*zgSqMLEF)pYK+)5ctrkisAH%c)IY&W}uebH13%9I=gc%#S~z&1WrB>^XjOJ>FOAhu*VTw3))%(zTwQe^enVWXEET`LGz%qN")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(11+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 11 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B6
