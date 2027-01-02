import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B3.result
def raw := trimStage Profile17B7.data 7 8 2 source
def mask : Nat := (eval% MaskColumns.widthMask "1{n3r}Vu&)xYiacPu<<Nr+($jIZ_t=Z#n0P2A`y^J2q0rd5g8S7HMns|8)Y^GMMCx~vy*y@Ho35E7TRnqHVb`0REQCxK?Otdw!lFK0LSCCZYB")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(7+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 7 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 9 = true := by decide +kernel
#print axioms fits0
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  fits0
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B2
