import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B7.result
def raw := trimStage Profile17B7.data 13 8 6 source
def mask : Nat := (eval% MaskColumns.widthMask "1k{U1YY#@:e^HRg0IkB#z2IV<kfb1fp^+VB>Cz8HeUnaMH&1@uHY3_`}L6XB}K7eZYjMtVR+@Sqd1:Z*%mhzo$$Scm%NJ:1FoY:<#>vtb4ubh!y{BN1RO1YUF~l#k(Ts:6hEr+egBQBq_D_0yFrauXuhASFl{U{Z>(d&V>;0")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(13+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 13 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 fits5))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B6
