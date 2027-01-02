import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B4.result
def raw := trimStage Profile28B7.data 19 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "T)(HY>b+^EZot$+S@u`$)8TP)1$<J;Q+P4fEQc6=Mf+=ZU8S|}eTe|OVJVAjgh5*t(Q`{nQdhDuWeJ%!+EFmB>ZwjN#e&Jg^Eja+9Eu(bFQ3UI9Gbi>1+^cf}I9x$}WF|N#WT**ID3otU`t4Cmi$sg#U8Z}*n@MvTNYfK#mO75BF(teRTx9a>n(yNg<")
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
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 3 = true := by decide +kernel
#print axioms fits5
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits5 fits8)))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B3
