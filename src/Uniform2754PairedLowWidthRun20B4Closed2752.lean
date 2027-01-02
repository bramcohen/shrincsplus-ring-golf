import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun20B5.result
def raw := trimStage Profile28B7.data 20 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "xR}r8|Lg|5Vw0UQ7E|S?qMdeu`0$N~~5stobTfWxz5ym{?(M)%*U7i|3S4N;6fscLV4z(*g_5%5yr%#shLQa(Rh`Ecu|5MoMfPmegMp2_tWTGjrTMu6)7Ter1}|`t@q@h(h$4zQu6{#rFU!wR87S#dx%q$mVCV0mS5ZVty$%_$}PVedI(lRv+!XGWB1ll&B~YGd&UBIQ`qHFKuYe#B|m#>(iQVoUNA=j8M2NBjVZr$~v1|+fhr5eKEXppM8zhf!y-`*W|5B_97pWi=F>`cRJ&0Of3&Eu}2!koiO~Df2A}@xnuS~0encZoJv~bT=-NlCEa*KT;_+1UUeaXUt=+8EY=jN?K_4`Mhd4QF-C62z>{Y3?Hol#n6l_u<w")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 20
def result := layer 20 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(20+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 20 raw enormous = true :=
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
theorem fits5 : MaskColumns.fitsSlice mask raw 5 2 = true := by decide +kernel
#print axioms fits5
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true := by decide +kernel
#print axioms fits7
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 (MaskColumns.appendFits fits5 fits7)))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B4
