import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 15)
def raw := trimStage Profile17B9.data 15 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "2OD03^X!A3wCn0P|k~#px+d+*=jvn$a6x(W0mCZp%RK!y-*cdeB5fHskK021KUDkX*JDV3wa~W$Fz$8O(;KpjO@e`M0hOl9vK1}Yj(R;vyp${vUW78a&WFyUy<}-@Q2pHO")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(15+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 15 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits4)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B10
