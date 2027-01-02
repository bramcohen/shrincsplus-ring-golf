import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun28B8.result
def raw := trimStage Profile28B7.data 28 9 7 source
def mask : Nat := (eval% MaskColumns.widthMask "<osNsOfb?$HzXx9d<J62x^7z4GB>xRotIz5B!+nE3k~fn|8JA{?xHF{)>Cwu4XkHNDSWFmm5;v~}0^#$h<`vPVLAr25<<(o@k~MH**WrW8<zpQt;HMT*p24e`m1eqM><yGtXtlckRJ~fT%g7~JbsL_ZHzv_hsYiJX3+}q&9)%^#Xim:q+Dl?!*N(6=UMZZ32hCXS3I$s1PV}sf`KQ8V>z!ODt!x|jWabyzWCU@7{c&)H&PU1<DhceqvSOK7}n%*E$")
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
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 2 = true := by decide +kernel
#print axioms fits6
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 (MaskColumns.appendFits fits6 fits8)))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B7
