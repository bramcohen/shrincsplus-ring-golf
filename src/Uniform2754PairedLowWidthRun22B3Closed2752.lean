import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 22 8 3 WidthRun22B4.result
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/++O+#+#+`'P'#'#'8T.3O3#3#3S.P.O.P.++O+#+#+..O.#.#.&R&P&O&P&`++O+#+#+V''O'#'#'))O)#)#)++O+#+#+''O'#'#']$O$$O$P$/4O4#/#4//O/Q)R)#/22O2#2#2//O/#/#/))O)#)#)V*R*O8S*..O.#.#3U.&&O&#&#&W.O.P.&&O&P&V%R%P%O%P%+1O1#+#1++O+Q''O'#'#'*)O)#)#)'+O+#'#+$'O'P'8T$$O$#$#$V..O.#.#.&R&O%&O&#%#&S&O8T%%O%#%#%`00O0#(#(nVk&g$$O$#$#$&.O.h.$u&($O$#(#$Q(i&&i&gQ&Q%%O%#%gU%&&O&h&0j0o%((O(#8("
def result := mkRes 22 mask raw
theorem ok : Ok 22 mask raw := ok_of 22 mask raw (hf := M (M (M (M (K mask raw 0 2) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B3
