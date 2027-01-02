import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 13 8 3 WidthRun13B4.result
def mask : Nat := eval% MaskColumns.decMask "11##1#+#+8O+W'#'//O/#/#)++O+#+#''P'#'P']$'$O$#$##..O.#.#.V&&O&#&#&'+O'#'#'&&O&#&#&]%#%Q%P$%%Q(g++O+#+#+S'#'8O'P$))O)#)#)''O'#'#'S$#$8O$Y(Q(#9//O/#/#/V))O)#)#)#2O2#9)/O)#)#)*)Q*#*)U8O*#9V..O.#&#&8O&W%#%S&U%O%P%R%S(S(O0(O(i++O+#+#+'R'#'8O'#$#$**O*#*#*''O'#'#'$$O$#$#$V(P(#9(h;&&O&#&#&S%#%8O%#0#0S%#$U%S(#(00O(#9((OD&.O.oP$j$#$($O$#(##n((O(#9$$TH&&O&i%R%O(0O(#9((Ti0#(#("
def result := mkRes 13 mask raw
theorem ok : Ok 13 mask raw := ok_of 13 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B3
