import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B4.result
def raw := trimStage Profile17B7.data 15 8 3 source
def mask : Nat := eval% MaskColumns.decMask "00##0#0#0S+#+7O+P'..O.#.#.++O+#+#+S'#'7O'a$#$--O-#-#-V&&O&#&#&'+O+#'#'--O-#&#&7O&a%#%7O%P(++O+#+#+V''O'#'#'))O)#)#)''O'#'#'S$#$Q$Q7Z(##..O.#.#.V))O)#)#)#1O1#1##..O.#)#)*)O)#*#*)R)#)**O*#*#*S8--O-#-#-S&#&7O&fQ%#%7O%Y$Q/#(h++O+#+#+S'O''O'P'*)O)#*#*''O'#'#'$$O$#$#$](##$(O(#8&&O&#&#&V%%O%#%#%f/#(Q/#(O7O(#A&-O-i-n-$n($O$#$#$&&O&j($O$#(lR#iC&&O&i&V(i/#(#(V%P%#/h#(O(#8(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(15+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 15 raw enormous = true :=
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
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits2) fits5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B3
