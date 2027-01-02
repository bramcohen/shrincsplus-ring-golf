import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 24 8 3 WidthRun24B4.result
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/+1O1#+#1++O+P+V'R'#'8O'Q33O3#3#3.R.P.O.P.++O+#+#+..O.#.#.&[&P&O&P&V++O+#+#+V''O'#'#')/O/#)#)++O+#+#+''O'#'#'`$P$#$#$/4O4#/#4V)/O/P/22O2#2#2//O/#/#/))O)#)#)U/U)S*O..O.#.#3V&&O&#&#&&.O.P.8T&&O&P&`%%O%#%#%+1O1#1#1S+O''O'#'#+*)O)#)#)++O+#+#1$'O'#'#'8T$$O$#$#$V..O.#.#.V%&O&#&#&V8S.%R%#&%%O%P%]0#(|i$$O$#$#'&.O.i$%O%h%%&O&P&$j$#$Q$#(O&j&g&&O&Qk%g%%O%Q8O&h&%nT&((O(#(#(S8("
def result := mkRes 24 mask raw
theorem ok : Ok 24 mask raw := ok_of 24 mask raw (hf := M (M (M (M (K mask raw 0 2) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B3
