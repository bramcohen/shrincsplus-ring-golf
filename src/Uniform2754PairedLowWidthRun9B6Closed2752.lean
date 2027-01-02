import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B7.result
def raw := trimStage Profile17B7.data 9 8 6 source
def mask : Nat := (eval% MaskColumns.widthMask "r+4;F!y12Sxt#yTUDSJD1Nwlt%0>im^jN`Kqg_*3q59wA(1;Zfb<`yLvES|6t00Lk0>B6JLC7z}7Jz3:PWK|;r6o}:Th|T0IoC<O&mK_6+8@}WkF8|{Yq26ft)mtRMdU55?{@5*9#r_oAhZFfo}RvYnfx:oM5+PY0kH")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(9+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 9 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits3)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B6
