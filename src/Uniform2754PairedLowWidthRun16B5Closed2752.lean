import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B6.result
def raw := trimStage Profile17B7.data 16 8 5 source
def mask : Nat := (eval% MaskColumns.widthMask "T1zGrD81iu0QgWR37H8E<T~kp>zDrrL;x^Q8rr{KQINB;?jowO9_`NJ4L23js;-ek{2+>i7-|lHDn0<a~c~F+go3<t$$FLZ`a&}Y;R1ZATLMr(U>7WoH0dwdFHl(y-Wl(Ys2%OPbb1=#Lee+uir3KAc&^AyN$=J%02nug7npVFzMwp&sD(6z|L&81@(")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(16+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 16 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B5
