import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 20 8 3 WidthRun20B4.result
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/++O+#+#+]'#'8O'Z.3O3#.#3..O.P.S&O'+O+#+#+..O.#.#.&R&#&8O&a%#%++O+#+#+V''O'#'#'))O)#)#)++O+#'#+''O'P'V$R$#$8O$Q//O/#/#4V)R)#/#2O2#2#2//O/#/#/))O)#)#)V*R*#*8O*Q..O.#.#.V&&O&#&#&eZ%P%#%#%8T++O+#+#1V''O'#'#'*)O)#)#)'+O+#'#+$'O'#$#'8Q'O$$O$#$#$V&.O.#&#.&&O&Q%P%#%#%Q&P&8Q&O%%O%#%#%](#((0O(#9.j.gVi&h&$$O$#$#$m.$j$#$n($O(j(k(&&O&#&gU&%%O%h%0Um&(j(#(0T%#("
def result := mkRes 20 mask raw
theorem ok : Ok 20 mask raw := ok_of 20 mask raw (hf := M (M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 3)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B3
