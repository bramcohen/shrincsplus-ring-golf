import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 11 8 3 WidthRun11B4.result
def mask : Nat := eval% MaskColumns.decMask "11##1#+#+8O+W'#'//O/#)#)++O+#'#'8O'W$#$V8O$#(##..O.#.#.S&#&8O&Q''O'#'#'&&O&#&#&S%#%Q%P$%%Qg(Q(#9++O+#'#'Q'Q8Q$#$))O)#*#*''O'#$#$$P$R$Q(#(U#((O;//O/#/#/V))O)#)#)#2O2#9))O)#)#)**O*#*#*))T8Q9*#=..O&#&#&8T%P%#%#%&P&Z8O%P$S(##Q(i((l++O+#'#'8O'Q$R$#$**O*#*##''O'#$#$8O$#(##V((O;(#=&&O&#%#%%P%R%Q(#(]0O00O(#90(OMk&#&Sh$m#$O(#9k%#$#(O;(P(|j%#%8O%Q((O(#:U00P"
def result := mkRes 11 mask raw
theorem ok : Ok 11 mask raw := ok_of 11 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B3
