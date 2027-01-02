import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 9 8 3 WidthRun9B4.result
def mask : Nat := eval% MaskColumns.decMask "++##+#+#+V'P'#'#'//O/#)#)++O'#'#'8S$S$##Q$Q$$O(#9..O.#.#&S&O8O&#%#%''O'#'#$&&O&#%#%U$%%O%#0#(S(g%(l++O+#'#'8O'U$#$#$))O)#*#*''O'#$#$8O$P#S9Q(Q(#=//O/#/#/S)#)8O)P*#2O;))O)#)#*8O*#*gS:PD&&O&#&#&U%8O%#%#(%&S$%%S0S(g%0O0i0(O(r'+O'#'#'8R2$8O$#$#$**O*#9''O$#$*(($O(#9$UH&&O&#%#%8O%O*08O0#9%%O%#(P0O0#9((lMsPj(%O$#(g#(O(#9%%O%#(O?(|9%%O%g*0S((#H(("
def result := mkRes 9 mask raw
theorem ok : Ok 9 mask raw := ok_of 9 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B3
