import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 14 8 3 WidthRun14B4.result
def mask : Nat := eval% MaskColumns.decMask "11##1#+#++P+R+Q'#'//O/#/#/++O+#+#+S'#'8O'Y$Q$#$O..O.#.#.V&&O&#&#&'+O+#'#'..O&#&#&8Z%#%U$%%O%h(++O+#+#+S'O''O'P'))O)#)#)''O'#'#'S$#$Q$Q8S(Q(#9//O/#/#/V))O)#)#)#2O2#9//O/#)#)*)O)#*#*)U8O*P#S9..O.#.#.&P&#&#&8Q%#%S&#&]%#%8O%W(#(00O(i++O+#+#+S'O''O'P'*)O*#*#*''O'#'#'$$O$#$#$V(P(#9((T&&O&#&#&S%O%%O%P%e#(#(00O0#9((l?&.O.h.kO&$l$($O$#(#(n($O(h#%%O$P(#G&&O&h&S%O(0O0#(#(Q(P#kO$#("
def result := mkRes 14 mask raw
theorem ok : Ok 14 mask raw := ok_of 14 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B3
