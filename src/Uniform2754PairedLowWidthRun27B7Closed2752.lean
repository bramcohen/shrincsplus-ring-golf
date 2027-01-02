import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun27B8.result
def raw := trimStage Profile28B7.data 27 9 7 source
def mask : Nat := (eval% MaskColumns.widthMask "6}BOR+R)AzX1LeXekH54o|AXTIoDL1l+Sv;=y>L;FdPcWlb2<DX;qM3f^|&-oR4%{xP(EI(&UjsoIP;Ew7op>+ZJmr$HZPoe@rBW0K-MWfjR)+?~2p+XB&Kd~d8>^I(&MPxS~U40tfE6QJ(Mn8vhDFzLq_FuFSwH<%cf_X2<Dy7#-fq^G;dP`q@k5c({^V_I1RAv?=~vQ2#wmGg23tQv93")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(27+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 27 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B7
