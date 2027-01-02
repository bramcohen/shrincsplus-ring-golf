import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B4.result
def raw := trimStage Profile17B7.data 16 8 3 source
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1S+#+8O+Q//O/#/#/++O+#+#+S'#'8O'a$#$..O.#.#.V&P&#&#&'+O+#'#'..O.#&#&8O&a%#%8O%P$++O+#+#+V''O'#'#'))O)#)#)''O'#'#']$#$8O$W(##//O/#/#/V))O)#)#)#2O2#2#2//O/#)#/*)O)P)8T**O*#*#*U#..O.#.#.S&O&&O&P&e#%#%8O%Y$Q0#(g++O+#+#+V''O'#'#'*)O)#*#*''O'#'#'$$O$#$#$''T8Q(#(Q(#9&&O&#&#&V%%O%#%#%eP$S0#((0O(#B..O.#.#.&Rg.n($O$#$#$&&O&h&($O$#(#(kO$#(u&&O&#&#&V0j(#$(T(%Rg%((O(#9R"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(16+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 16 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B3
