import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun12B10.result
def raw := trimStage Profile17B9.data 12 8 9 source
def mask : Nat := (eval% MaskColumns.widthMask "TV52gvqa*?u1M<iiRT#mzSH|eczPVM><u#o`J#1CVGrfufF-$e`2}FXcv9P5}+&Ild20p(JgkDH4bh@ZoGMf@2_z3-KiXqK45F3-!%+85SbI3nnv(t8SfOd-2")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(12+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 12 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits4)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B9
