import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B4.result
def raw := stage Profile17B7.data 17 8 3 source
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1S+O++O+P+//O/#/#/++O+#+#+U'Q'#'O8Z$#$..O.#.#.V&R&#&'+O+#'#'..O.#.#.&&O&#&#&_%8O%#%g++O+#+#+V''O'#'#'))O)#)#)''O'#'#']$#$8O$W(#(//O/#/#/V))O)#)#)#2O2#2#2//O/#/#/))O)#)#)V**O*#*#*V..O.#.#.V&&O&#&#&eU%#%#%8Z(#(++O+#+#+V''O'#'#'*)O)#*#*''O'#'#'$$O$#$#$''O'Q8O$#(#(U#&&O&#&#&V%%O%#%#%W&U%Z0#0(0O(i8O;..O.#.#.&Rg.n($O$#$#$&h&h&(h$#(#$k$O((i9n&&O&#&#&V0j0hR(#(%Ri(O(#9U("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(17+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 17 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 3 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 3 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 3 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem part8 : test raw offers 8 1 = true :=
  MaskColumns.slice_of_fits fits8 (by decide)
#print axioms part8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits2) fits5) fits8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B3
