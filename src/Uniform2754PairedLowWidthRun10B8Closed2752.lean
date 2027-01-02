import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B9.result
def raw := trimStage Profile17B9.data 10 8 8 source
def mask : Nat := (eval% MaskColumns.widthMask "1E*(3O;t#-myR6B9n1rEC`F(F#YfwDFMbJ4Fs^f%-r@V2v37gufB_M8Zfa&Me}C4=rtxmml8uD=HsYaKIeSu{;V!u5EQF~uYXzo=fG}!6W_Tx^&uW#*K7uSzC#uhuY;4}qv*17Z4JqSKTLpAp&*")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits4)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B8
