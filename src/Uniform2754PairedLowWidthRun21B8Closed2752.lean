import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B9.result
def raw := trimStage Profile28B9.data 21 8 8 source
def mask : Nat := (eval% MaskColumns.widthMask "IGjVV6M&_Apm+1iEksyZ)#CZCYB<jsddze#m|&v?Ck_LNUI|:LhS{~jl&705%QlL#ltA?DlO6d$afGYN%uFcXcl0MqRWYG)1U@F*tqa?w~Ttwsgwy7qWG)>eGozW6w36hRK2Bd=5ARL1h(BZh|S|!p^x")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(21+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 21 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 2 = true := by decide +kernel
#print axioms fits1
theorem fits3 : MaskColumns.fitsSlice mask raw 3 3 = true := by decide +kernel
#print axioms fits3
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits3 fits6)))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B8
