import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 27 9 3 WidthRun27B4.result
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/+1O1#+#1++O+P+`''O'#'#'33O3#3#3V..O.#.#.++O+#+#+..O.#.#.`&&O&#&#&V++O+#+#1V'R'#+)/O/#)#/++O+#+#+''O'#'#'e#$O/4O4#4#4V)/O/#/#/22O2#2#2//O/#/#/))O)#)#))/O/P/))O)P)V.3O3#.#3..T&P.#&#.V8Q.O&&O&#&#&`%R%O+1O1#1#1V''O'#'#+*)O)#)#)++O+#+#1''O'#'#'V$R$X..O.#.#.V&&O&#&#&_.%T&S%P%O%P%Vm3Vm.$'O'#$#'..O.#.g$%i%g8Q&#.$s$O&l.V%l&S%O8Q&g%h%i%jP(j(g(0O(P$"
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (M (M (M (K mask raw 0 2) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B3
