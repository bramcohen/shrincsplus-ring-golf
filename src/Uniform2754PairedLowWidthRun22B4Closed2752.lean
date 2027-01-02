import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun22B5.result
def raw := trimStage Profile28B7.data 22 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "FpT%%yi<N;fD<g4!+0:(L^>1p4zvBNy`|EHvj=1>W;vwE61&Gmu*$3P46h4l5BrYoEa#UKEZtFS*u{frGfpn5Xqt~@13jhK|xeSWdKow6K^u)V!e$$9=y+@6G1!KfM{v8!OLcbD@VlzT+TXM&!`8):KT6kx:pDz`D!|$e`Nm>YS?ly(X>b)Z_%MDDJsw#q2W`0s>WAH#gC3W:j|=NkL9!NRR`aHuBRZ;s=>$=*{fSUCwSo9);t2o$^C<=1t*;q8GhsDvk3r)Ggoup6#MyUzH`OVxxO>1!)lYsEo`G}Jf#v2qt):o@`TpV4q!_TZqX}r#R4Q9WhhNLiKEkA)x!!LNd)2SJre<<y*Niiu_*0<*|#OX2R!")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 22
def result := layer 22 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(22+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 22 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B4
