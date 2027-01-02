import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 10 8 3 WidthRun10B4.result
def mask : Nat := eval% MaskColumns.decMask "+1##+#+#+8X'#'#'//O/#)#)++O+#'#'8O'P$S$W#$$O$#9..O.#.#.S&#&8O&P%''O'#'#'&&O&#&#%S%g&%O%P(%R(S(i++O+#'#'8O'W$#$))O)#*#*''O'#$#$8O$P(S(##S9((O;//O/#/#/S)#)8O)Q#2O;))O)#)#)**O*#*##ZD&&O&#&#&V%%O%#%#%&&O&P$Q%P%8S(Q0#(g%0O(i(m'+O+#'#'8O'Q$P$#$#$**O*#*##''O'#$#$8O$#9Sh((OD&&O&#%#%8O%U0#(##Q%P(Q0P#(0O(i(#Mm&#&Sh$h%h(#(O(#9i%h(#(O;(UH%h%#%#%8Q0#(#(O<U(P("
def result := mkRes 10 mask raw
theorem ok : Ok 10 mask raw := ok_of 10 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B3
