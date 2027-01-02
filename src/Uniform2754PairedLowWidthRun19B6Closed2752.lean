import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B7.result
def raw := trimStage Profile28B7.data 19 8 6 source
def mask : Nat := (eval% MaskColumns.widthMask "2Le)fqkS)bF4&XiSGRHALRHB2o+HX8TqQ{kQ{!P?Xa6!E;jk7MqIy26@D4c179$&RmiB`qc;5BtplUD4-uFPIflc5_=Z3!}nfQGn14ujEz`VOg~{>Y_p9n$n}?LY2n;XYo193S2F`e=7klpOz(B{gVvxCVFBPXVFyX`a!!Xk;}+FCE`s^-VPVkOOLLW1kFRDh`4u")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(19+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 19 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 fits6))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B6
