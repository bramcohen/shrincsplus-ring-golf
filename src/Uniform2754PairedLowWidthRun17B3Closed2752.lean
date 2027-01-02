import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowWidthRun17B4Closed2752
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := stage Profile17B7.data 17 8 3 WidthRun17B4.result
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1S+O++O+P+//O/#/#/++O+#+#+U'Q'#'O8Z$#$..O.#.#.V&R&#&'+O+#'#'..O.#.#.&&O&#&#&_%8O%#%g++O+#+#+V''O'#'#'))O)#)#)''O'#'#']$#$8O$W(#(//O/#/#/V))O)#)#)#2O2#2#2//O/#/#/))O)#)#)V**O*#*#*V..O.#.#.V&&O&#&#&eU%#%#%8Z(#(++O+#+#+V''O'#'#'*)O)#*#*''O'#'#'$$O$#$#$''O'Q8O$#(#(U#&&O&#&#&V%%O%#%#%W&U%Z0#0(0O(i8O;..O.#.#.&Rg.n($O$#$#$&h&h&(h$#(#$k$O((i9n&&O&#&#&V0j0hR(#(%Ri(O(#9U("
def result := mkRes 17 mask raw
theorem ok : Ok 17 mask raw := ok_of 17 mask raw (hf := M (M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 3)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B3
