import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B4.result
def raw := trimStage Profile17B7.data 15 8 3 source
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1S+#+8O+P'//O/#/#/++O+#+#+S'#'8O'a$#$..O.#.#.V&&O&#&#&'+O+#'#'..O.#&#&8O&a%#%8O%P(++O+#+#+V''O'#'#'))O)#)#)''O'#'#'S$#$Q$Q8Z(##//O/#/#/V))O)#)#)#2O2#2##//O/#)#)*)O)#*#*)R)#)**O*#*#*S9..O.#.#.S&#&8O&eR%#%8O%Y$Q0#(g++O+#+#+S'O''O'P'*)O)#*#*''O'#'#'$$O$#$#$](##$(O(#9&&O&#&#&V%%O%#%#%e#0#(Q0#(O8O(#B&.O.h.m.$m($O$#$#$&&O&i($O$#(kR#hD&&O&h&V(h0#(#(V%P%#0g#(O(#9(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem broadOK : wideTest 15 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B3
