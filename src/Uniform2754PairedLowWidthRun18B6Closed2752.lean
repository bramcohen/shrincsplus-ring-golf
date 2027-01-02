import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B7.result
def raw := trimStage Profile28B7.data 18 8 6 source
def mask : Nat := (eval% MaskColumns.widthMask "ubAIV6G_;c8j<51(@R$dz6UB=pA!(2?!t;jdI1p0$L5vQ-7_4mn_F8VvHYW$Z(8fBnb{9!||o!DCn6*;Vipykj>_6FmQ_+rvM$1#eoBLl-%i5NZW&+YG`F$q#Qd1o>_kbgFp`R@V|I$~0PUEKAnLB_td2$K~<m}EGh7rssvSY-")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 18
def result := layer 18 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(18+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 18 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B6
