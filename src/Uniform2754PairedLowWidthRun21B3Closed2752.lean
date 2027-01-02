import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 21 8 3 WidthRun21B4.result
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/++O+#+#+`'P'#'#'8T.3O3#.#3..O.Y.++O+#+#+..O.#.#.&R&#&8O&a%#%++O+#+#+V''O'#'#'))O)#)#)++O+#'#+''O'P']$#$8O$Q/4O4#/#4//O/Q)R)#/22O2#2#2//O/#/#/))O)#)#)V*R*#*Q*Q..O.#.#.V&&O&#&#&W.S.&&S&V%R%#%8O%Q++O1#+#1Q+Q''O'#'#'*)O)#)#)'+O+#'#+$'O'#$#'8Q'O$$O$#$#$V..O.#.#.&R&O%&O&#%#&V8Q&O%%O%#%#%]0g00O0#(#(nVn$$O$#$#$m.$l$n($O$#(g((O(i&&O&#&gV%%O%iU%m&(j(m0g#(O("
def result := mkRes 21 mask raw
theorem ok : Ok 21 mask raw := ok_of 21 mask raw (hf := M (M (M (K mask raw 0 2) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B3
