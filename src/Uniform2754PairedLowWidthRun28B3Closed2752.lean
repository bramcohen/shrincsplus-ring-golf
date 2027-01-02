import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 28 9 3 WidthRun28B4.result
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/11O1#1#1++O+#+#+`''O'#'#'33O3#3#3V..O.#.#.++O+#+#+..O.#.#3U.V&&O&#&#&V++O+#+#1V'R'#+)/O/#/#/++O+#+#+''O'#'W'`/4O4#4#4V)/O/#/#/22O2#2#5//O/#/#4))O)#)#/)/O/#/P)O)#)#)V.3O3#.#3V&.O.#&#.S.O8T&&O&#&W&]%O+1O1#1#1V'+O+#'#+))O)#)#)++O+#+#1''O'#'#'U+$R$#'V..O.#.#.V&&O&#&#&_.%T&S%P%O%P%Vm3Vm.$'O'#'#'..O.#.g$j%g8Q&#.$v&l.V%l&S%O8Q&g%%O%i%l&(j0g(0O0#(O"
def result := mkRes 28 mask raw
theorem ok : Ok 28 mask raw := ok_of 28 mask raw (hf := M (M (M (M (K mask raw 0 2) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B3
