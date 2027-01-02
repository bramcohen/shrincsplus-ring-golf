import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 23 8 4 WidthRun23B5.result
def mask : Nat := eval% MaskColumns.decMask "11+/1+9P+Q'+8/+'944/2/)911+9'8+8)+'R':$$Q+U'$$*#33.+.8&&P:O..&'.&9++')+'9..&..&9P'P%%P9%%$P%&%&g&&%O$%((++'/+'9P+U)'8$$//)#)*)**++':$$P*'$P''$'O8#P$P#R$((O44/2/)/))P8Q//)#O)**55##2#9//))/))**P#)**#Q*Q#))*#)#T*#9..&..&9Y:%%P$&%&$$P:%%P%&%&$$&&%&O%$(P$&$%(R%($g11+)+'9O''R++'*'$'$$))*#)**##++':$$''$#'$$#(P$Q#P#'(S($#9..&:%%S%8&&%%&%%$(P(&$%((.O%&%8(&O$&$%(Q8((gO$(R%%(Ol'.mT%(&$%((''$#$#(##..&i($g$#%((##P$T(#$#9g#Sh:%$T$$&&h((##Og%iO%h$(P(g#j((O9O#o("
def result := mkRes 23 mask raw
theorem ok : Ok 23 mask raw := ok_of 23 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B4
