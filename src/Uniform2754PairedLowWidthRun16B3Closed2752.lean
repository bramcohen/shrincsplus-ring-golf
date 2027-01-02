import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B4.result
def raw := trimStage Profile17B7.data 16 8 3 source
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1S+#+8O+Q//O/#/#/++O+#+#+S'#'8O'a$#$..O.#.#.V&P&#&#&'+O+#'#'..O.#&#&8O&a%#%8O%P$++O+#+#+V''O'#'#'))O)#)#)''O'#'#']$#$8O$W(##//O/#/#/V))O)#)#)#2O2#2#2//O/#)#/*)O)P)8T**O*#*#*U#..O.#.#.S&O&&O&P&e#%#%8O%Y$Q0#(g++O+#+#+V''O'#'#'*)O)#*#*''O'#'#'$$O$#$#$''T8Q(#(Q(#9&&O&#&#&V%%O%#%#%eP$S0#((0O(#B..O.#.#.&Rg.n($O$#$#$&&O&h&($O$#(#(kO$#(u&&O&#&#&V0j(#$(T(%Rg%((O(#9R"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem broadOK : wideTest 16 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B3
