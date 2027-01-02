import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 23 8 7 WidthRun23B8.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9R')'9$//)#/)8*++''+'9P)'8$$';$R$'$8#O$9#8.8+..&8O&.R9'&&%&%'+'*'8$$..&;%&8$O%gO%&&%O(P$&hO%g%$((#++')'9$P;$''$*'$9))*#)**##';$8O$#'$$(#'$:(P'$#$((##$$##(#9//)2/)9P)R9#)*922#<);*8O*#*8##P9#P**#*#9**g;..&D%O%%&%8$P$P$(P&8%8P$%8((%;((#&O(%((g%%(9h++')'8$$'O:P'$#'$8(*)*#*#9''$$'$:O#$((##$:(#Q(#$#R#<&&%&8%8P?$O((#P#%((gP9(8O(#%iP9hP#(i((m.&$&%%$$iRg$#%((##$$##(#9&&%$%$g#i(#9V((#<(#m&%%g$((Q8(8g(#(#9OlO((0(P00#k((O;("
def result := mkRes 23 mask raw
theorem ok : Ok 23 mask raw := ok_of 23 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B7
