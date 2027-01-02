import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 16 8 3 WidthRun16B4.result
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1S+#+8O+Q//O/#/#/++O+#+#+S'#'8O'a$#$..O.#.#.V&P&#&#&'+O+#'#'..O.#&#&8O&a%#%8O%P$++O+#+#+V''O'#'#'))O)#)#)''O'#'#']$#$8O$W(##//O/#/#/V))O)#)#)#2O2#2#2//O/#)#/*)O)P)8T**O*#*#*U#..O.#.#.S&O&&O&P&e#%#%8O%Y$Q0#(g++O+#+#+V''O'#'#'*)O)#*#*''O'#'#'$$O$#$#$''T8Q(#(Q(#9&&O&#&#&V%%O%#%#%eP$S0#((0O(#B..O.#.#.&Rg.n($O$#$#$&&O&h&($O$#(#(kO$#(u&&O&#&#&V0j(#$(T(%Rg%((O(#9R"
def result := mkRes 16 mask raw
theorem ok : Ok 16 mask raw := ok_of 16 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B3
