import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B9.result
def raw := trimStage Profile28B9.data 23 8 8 source
def mask : Nat := (eval% MaskColumns.widthMask "ubAOUYIoueO5fJ`$U2_>MT5}9<u?pofV{!hZ6#e2B5y4~O|&2g5%Om(hZOFIFm=M!Uiv088i6gUFqY*%s(hadt+mctJs+6arZC!`H|mE$8{spi=Y_3b`tqNY>z~%@K=$|Z&^QC~gJGMIu1umY8J:$V<p:y{=7q<hQ`Z7d``ZBT")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(23+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 23 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B8
