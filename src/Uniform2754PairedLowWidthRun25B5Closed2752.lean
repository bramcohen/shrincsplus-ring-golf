import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun25B6.result
def raw := trimStage Profile28B7.data 25 8 5 source
def mask : Nat := (eval% MaskColumns.widthMask "J@h|X<r>_6Kc~>J;~}{aXfhUvxF|#<ZN!$+bQoId-a{vIzUE2!cv*}4LeZZq+YIIRJ^-Gz8L0?$yeLt$9JxV??j_%eC-lQ%r{0&qGs|_5)?eTWa%>C+R8>CI9P41H=B{5Qln`HzzuDL=s`R6=LN?<Gy&(E<`CPiC^lz=b|DO;ZdHsU)F}AkVlFb%dtF`Z;LWeM+u=k$uF}$vcBw-f2hiW4_ipGaYULfAf24;I*`Ci~8nHIU!lCb3$6fd2ljSTv$ZcTOh-*^>rROih{EOovs@I@I+JtAhAKi?c#N")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 25
def result := layer 25 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(25+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 25 raw enormous = true :=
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
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true := by decide +kernel
#print axioms fits7
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 (MaskColumns.appendFits fits5 (MaskColumns.appendFits fits6 fits7))))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B5
