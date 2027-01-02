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
def mask : Nat := eval% MaskColumns.decMask "00##0#0#0S+O++O+P+..O.#.#.++O+#+#+U'Q'#'O7Z$#$--O-#-#-V&R&#&'+O+#'#'--O-#-#-&&O&#&#&_%7O%#%h++O+#+#+V''O'#'#'))O)#)#)''O'#'#']$#$7O$W(#(..O.#.#.V))O)#)#)#1O1#1#1..O.#.#.))O)#)#)V**O*#*#*V--O-#-#-V&&O&#&#&fT%#%#%7Z(#(++O+#+#+V''O'#'#'*)O)#*#*''O'#'#'$$O$#$#$''O'Q7O$#(#(U#&&O&#&#&V%%O%#%#%W&U%Z/#/(/O(j7O:--O-#-#-&Rh-o($O$#$#$&i&i&(i$#(#$l$O((j8o&&O&#&#&V/k/iR(#(%Rj(O(#8U("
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
