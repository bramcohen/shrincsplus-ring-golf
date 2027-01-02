import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B5.result
def raw := stage Profile17B7.data 17 8 4 source
def mask : Nat := eval% MaskColumns.decMask "00+.+7''P9O++')+'7$..)#.))**++'++'7$P)P$O'9$$#++'$'$$##''$O*#7-7+--&7O&--&S'&7%$++'*+''$$--&9%Q$&%&h&&%&O%hP$&$%(Ph%((h++')+'7$P:$''$*'$7(..)#)**##+'9$$(''$*'$$##P8(R($#P$$##O8..)1.)8P)U#)*)**11##1#8..)9**))*#)**hP*U#*#8)*hR--&:%T%%&&%%&%%$(O&$&$%(P%&&%7Q$&$%(Q7$(hP(%(P%%(($j++')+''$$P9O''$*'$$(())*#*#8'7$'$$((O$#$#(##P7(#P$(#$#8$$##(Q&&%&&%7$P%Q(P$%$(##P#%(S8((P(#%j%%#((#8P#S(O:--&$i$$Ok($h$#%(i$$(#$#8i$%((O%%h$#8Ql$m$n&&%%i((S(##O(h#8%%##(l((%Qh##(R(O:(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(17+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 17 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 1 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 2 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 2 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits2) fits4) fits6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B4
