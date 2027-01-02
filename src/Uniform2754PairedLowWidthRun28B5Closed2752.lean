import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun28B6.result
def raw := trimStage Profile28B7.data 28 9 5 source
def mask : Nat := (eval% MaskColumns.widthMask "5DS!^RkongAakQ#W)gSn{Pk`*zFSYApBdsa_(n**vl!I&zlu{NAbRuK)0XW&&LyYsV&VCdbr?6)6j)*l!EazL5?2vpBo{}}xz=3wvltbjug4th0lBkUKwQO+&EmPg7cxjSDT<2D|s?EKIS+l#AN<~XW9mUSX)eL?3*F#ecA2+5=hd<Ddb?Q>1*w>WN*@Z4KQQpF}?Nmmf=I!2b^|_yd>m*dRdgjwSAy+GE|MwmoBVS~Vm8tC=2L7~eQ6@X3dKrRL+QLj8$mN1>KZuhTwSAL?19hMlww3(_%m8vaRFmaYBX#AOSrgx(ekdl+PE7bm0pm_n@x{1")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 28
def result := layer 28 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(28+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 28 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 1 = true := by decide +kernel
#print axioms fits4
theorem fits5 : MaskColumns.fitsSlice mask raw 5 1 = true := by decide +kernel
#print axioms fits5
theorem fits6 : MaskColumns.fitsSlice mask raw 6 1 = true := by decide +kernel
#print axioms fits6
theorem fits7 : MaskColumns.fitsSlice mask raw 7 1 = true := by decide +kernel
#print axioms fits7
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 (MaskColumns.appendFits fits5 (MaskColumns.appendFits fits6 (MaskColumns.appendFits fits7 fits8)))))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B5
