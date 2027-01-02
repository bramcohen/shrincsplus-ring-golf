import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B9.result
def raw := trimStage Profile17B9.data 16 8 8 source
def mask : Nat := (eval% MaskColumns.widthMask "J{@nwtLC}BvxI{*xcnz+t3Zf#taGHTfZF0=@^-oMb#peLL5V*R*#QO<*ZM17m`pwNdRpiF*T7s=<CA?^5UfFY&GOaR*2nV`Ax_^1mXo~l~q5OaxWpMam98}~V4B;SPKinan1(5rHbt<Xv}$>$jS8Uh8L@eO7Btk")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(16+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 16 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B8
