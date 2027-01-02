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
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1S+#+8O+P'//O/#/#/++O+#+#+S'#'8O'a$#$..O.#.#.V&&O&#&#&'+O+#'#'..O.#&#&8O&a%#%8O%P(++O+#+#+V''O'#'#'))O)#)#)''O'#'#'S$#$Q$Q8Z(##//O/#/#/V))O)#)#)#2O2#2##//O/#)#)*)O)#*#*)R)#)**O*#*#*S9..O.#.#.S&#&8O&eR%#%8O%Y$Q0#(g++O+#+#+S'O''O'P'*)O)#*#*''O'#'#'$$O$#$#$](##$(O(#9&&O&#&#&V%%O%#%#%e#0#(Q0#(O8O(#B&.O.h.m.$m($O$#$#$&&O&i($O$#(kR#hD&&O&h&V(h0#(#(V%P%#0g#(O(#9(("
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
