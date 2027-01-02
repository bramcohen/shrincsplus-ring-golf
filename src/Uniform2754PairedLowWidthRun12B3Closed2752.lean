import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 12 8 3 WidthRun12B4.result
def mask : Nat := eval% MaskColumns.decMask "11##1#+#+8O+W'#'//O/#/#)++O+#'#''P'R'S$S$O8O$P#..O.#.#.V&&O&#&#&''O'#'#'&&O&#&#&U%Q%#%O8S$S(g++O+#+#'S'O8O'#$#$))O)#)#*''O'#'#'S$#$8O$P(S(##((O(#9//O/#/#/V))O)#)#)#2O2#9))O)#)#)*P*#*#*)P)Q8O*#9Q;..O.#&#&8O&W%#%`8O%P$S0#(S(g((l++O+#'#+'P'P'$'Q$#$**O*#*#*''O'#$#'$$O$#(#(S$O8O(#9n&&O&#&#&S%#%8O%#0#(S%U0#0Q0h#00O(#KtP$j$#$($O$#(##k%#$((O(#9V|#%g%%O%P%((O(#9V00O0#(#("
def result := mkRes 12 mask raw
theorem ok : Ok 12 mask raw := ok_of 12 mask raw (hf := M (M (K mask raw 0 3) (K mask raw 3 4)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B3
