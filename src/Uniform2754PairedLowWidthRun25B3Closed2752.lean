import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 25 8 3 WidthRun25B4.result
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/+1O1#+#1++O+P+V'R'P'O'P'33O3#3#3.V.O.#.#.++O+#+#+..O.#.#.]&O&&O&P&V++O+#+#1U+'R'O)/O/#)#/++O+#+#+''O'#'#'`$R$#$/4O4#4#4S/O)/O/P/22O2#2#2//O/#/#/))O)#)#))/O/P/))O)P)V..O3#.#3Q.Q&&O&#&#.&.O.Q8Q.O&&O&#&#&`%%O%#%#%+1O1#1#1S+O''O'#'#+*)O)#)#)++O+#+#1''O'#'#'V$P$#$P$S$..O.#.#.V&&O&#&#&_.%R%#&%%O%Y%S0Om3n%l.$'O'#$#'&.O.#.g$%O%j&O&Q$j$#$V&l.&&O&#&o&%%O%#%O8O&#&O%l%U&(0O(#(g((Q8("
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (M (M (M (K mask raw 0 2) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B3
