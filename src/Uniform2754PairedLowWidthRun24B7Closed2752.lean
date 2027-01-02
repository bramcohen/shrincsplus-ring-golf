import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 24 8 7 WidthRun24B8.result
def mask : Nat := eval% MaskColumns.decMask "+8/+9'P9'Q')'://)#/)8*++'++'9P)'8$$';$R$'$8#O$:##.8+..&8O&.R9'&9%'+'*'8$$..&;%&8$O%%$O%&&%%gP$&$O(Q%$((#++')'9$P>$*'$9))*#)**##';$8O$#'$$(#P9(R#$((##$$(#(#9//)2/)9P)R9#)*922#</):*8))*#)**##P9#P**#*#9**#<..&G%%&%8$P$P$Q&8%8P$&%%$(&%:((#P(%((g%%(9h++')'9$P:$$''$#'$8(*)*#*#9'8$'$9O$#$((##'$9Q$$(#$#9O#<&&%&8%8P?$O((#P#%(S9O(P#%iO(9#R#(i((m.&$&%%$$iR%&$#%((##$$##(#9&&%$%$j(#(#9V$(#<o&%%i(S(8%%(#0(#8OlO((%(P00#k((O;O"
def result := mkRes 24 mask raw
theorem ok : Ok 24 mask raw := ok_of 24 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B7
