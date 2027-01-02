import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 19 8 3 WidthRun19B4.result
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/++O+#+#+]'#'8O'Y$.3O3#.#3..O.P.&R&O'+O+#+#+..O.#.#.&P&#&#&8d%#%++O+#+#+V''O'#'#'))O)#)#)'+O+#'#'8O'Z$R$#$8O$Q//O/#/#4U/)R)O#2O2#2#2//O/#/#/))O)#)#)V*P*#*#*8T..O.#.#.V&&O&#&#&eW%O%%O%P%U$++O+#+#1V''O'#'#'*)O)#)#)''O'#'#+$R$#$'R'#'$$O$#$#$V&.O.#&#.&&O&Q%%O%#%#%%&O&Q&T&%%O%P%](#(8O(#9.j.gV%&O&h&$$O$#$#$k&#.$j$#$n((O(r&&O&#&gU&%%O%h%(UkO&(0O0#(#(0U"
def result := mkRes 19 mask raw
theorem ok : Ok 19 mask raw := ok_of 19 mask raw (hf := M (M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 3)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B3
