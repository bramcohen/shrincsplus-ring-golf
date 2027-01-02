import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun27B4.result
def raw := trimStage Profile28B7.data 27 9 3 source
def mask : Nat := (eval% MaskColumns.widthMask "3|d4%}}M?b*S@:dXI~I:Lmn*Dyj7c#Dh:1K;@ZB}6Y$(k1I01X:V60Xz}^:::%&6h44+Y!&&V(3ES1T>0E!eN$X$txWXsa2!Bp%A7&?>R;KzFc8l47&VAr;3H2r!(zLuA=2R@=i25gRwq=`?s~ISt3!5pE;;Lv&dofZ`@")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(27+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 27 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 2 = true := by decide +kernel
#print axioms fits6
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 (MaskColumns.appendFits fits6 fits8))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B3
