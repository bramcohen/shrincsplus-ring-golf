import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 18)
def raw := trimStage Profile28B9.data 18 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "F+;`?r(P4r+tJXp>b_^(t_AmakqH8o^qqJ@o6Y5<mtMp36gr1S(HNysU{4g4&rG@)5%)Qmm*I<?JD4~-B&nl{z!`wO7wOOGx&t>2FDh#=NV=!{CKT(^{JQgj&?1bEC3Ch>$Y%&7v&8")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 18
def result := layer 18 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(18+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 18 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits4)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B10
