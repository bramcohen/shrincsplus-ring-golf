import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B5.result
def raw := trimStage Profile28B7.data 23 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "2Z~M2AWg^~u^%DbJHn6(@z>y0>~nBi_(MRJSe_aO|`?hXsn#@I?sJ:YL50hBg|@7#f^T$`;m>7{RR*hZ{vFQLuzl}wrHV?I}T0mYooc^mKF@5r)Mi!ol*):6=T=fT?0TLWSKi^U#d~!<N&TJRYo9}T3$Tze@iysKkOp2#_4{49M5R1twRzKh*!Hoj<JF9)Wsu3OCdZui$>{NY!O_E*H}}CpWJthqrMtEg&~ya(?G9kIWgT=2G=~sN~VoZ|$$S<u|%}S:#dr_f7VhT)%jEz)i~t~_fD:V#+3!fT)`qhqA1gUw49S>SnL|O!V+0aME5(q<$)ecX`?NwORwkNsu8C2$3r%kFr4O_wL}MUa8~ul>sP}RQKgx|R!myqqY;:tj_<9AvE>F<QF`Y=`>aB|V0")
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B4
