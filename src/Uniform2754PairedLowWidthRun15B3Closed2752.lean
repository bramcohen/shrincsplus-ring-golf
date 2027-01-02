import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 15 8 3 WidthRun15B4.result
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1S+#+8O+P'//O/#/#/++O+#+#+S'#'8O'a$#$..O.#.#.V&&O&#&#&'+O+#'#'..O.#&#&8O&a%#%8O%P(++O+#+#+V''O'#'#'))O)#)#)''O'#'#'S$#$Q$Q8Z(##//O/#/#/V))O)#)#)#2O2#2##//O/#)#)*)O)#*#*)R)#)**O*#*#*S9..O.#.#.S&#&8O&eR%#%8O%Y$Q0#(g++O+#+#+S'O''O'P'*)O)#*#*''O'#'#'$$O$#$#$](##$(O(#9&&O&#&#&V%%O%#%#%e#0#(Q0#(O8O(#B&.O.h.m.$m($O$#$#$&&O&i($O$#(kR#hD&&O&h&V(h0#(#(V%P%#0g#(O(#9(("
def result := mkRes 15 mask raw
theorem ok : Ok 15 mask raw := ok_of 15 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B3
