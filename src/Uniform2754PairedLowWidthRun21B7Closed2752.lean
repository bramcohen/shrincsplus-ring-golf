import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B8.result
def raw := trimStage Profile28B7.data 21 8 7 source
def mask : Nat := (eval% MaskColumns.widthMask "1O$op61N{Do(nz|j<bV59{jPr!?:XxpPkiPwt0u?L#tFs{*_W8FeY!Eo;X5bf|10_Z5rWo4jZ)5w2o1QxlY?4>+G@FMB%)MEz;va9$mc9q0A$it(dsBd~fi_1TdOf{6ui~@O4cl#`;Xr<}2>@aUJ0P8N}_")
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
theorem fits3 : MaskColumns.fitsSlice mask raw 3 2 = true := by decide +kernel
#print axioms fits3
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits3 fits5)))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B7
