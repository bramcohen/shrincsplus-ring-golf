import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 23 8 3 WidthRun23B4.result
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/++O+#+#+`'R'#'8O'Q33O3#3#3.R.P.O.P.++O+#+#+..O.#.#.&R&S&P&8^++O+#+#+V''O'#'#')/O/#)#)++O+#+#+''O'#'#'`$$O$#$#$/4O4#/#4V)/O/P/22O2#2#2//O/#/#/))O)#)#)e#*O..O.#.#3V&&O&#&#&W.O.P.&&O&P&]%O%%O%P%+1O1#+#1++T''O'#'#'*)O)#)#)++O+#+#+$'O'#'#'8T$$O$#$#$V..O.#.#.&U%&O&#%#&S&O8T%P%#%#%8^0P0#(#(nVk&g$$O$#$#'&.O.h.$%m&S&(h$#(#$8T&j&g&&O&Qk%g%%O%P%&&O&h&0nTg(O(#8(#("
def result := mkRes 23 mask raw
theorem ok : Ok 23 mask raw := ok_of 23 mask raw (hf := M (M (M (M (K mask raw 0 2) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B3
