import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B10.result
def raw := stage Profile17B9.data 17 8 9 source
def mask : Nat := (eval% MaskColumns.widthMask "5>6|!8DjIjQny!$@Dw{@QP%E3Xc46da|u!^<%d7_jY(#B8HXD~Dyq7E4LQ1bm#W}&W{BeWx?FJHo<%pz9ppoaDP8E$iYI%0Y4uW2Cl*2R*@I5TIpd_t8bA$FLE)?9P#m7K}Fe@")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(17+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 17 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits3)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B9
