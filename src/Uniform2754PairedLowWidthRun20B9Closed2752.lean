import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun20B10.result
def raw := trimStage Profile28B9.data 20 8 9 source
def mask : Nat := (eval% MaskColumns.widthMask "J{@nwtLC}BvqD}|@QD^kkq?c!kxt#nf)telC>X0&y{ooGBx2+6NUM^(|Px6_?@}*k?&myHYK)_L+1%sZepEk:@%}Ig=;)FgvXcBtthO~bl}cm%F6k6acg!EeAQbm7Gl:IYX7kEr=LuMHfB=};M9Z:xSh7`|)gfG")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 20
def result := layer 20 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(20+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 20 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B9
