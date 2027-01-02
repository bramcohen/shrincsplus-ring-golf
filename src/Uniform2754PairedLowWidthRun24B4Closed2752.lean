import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 24 8 4 WidthRun24B5.result
def mask : Nat := eval% MaskColumns.decMask "11+/1+9P+R+O/++'844/2/)/))11+:''+8)+'9O''Q$T$R'$$*#33.+.9&P:&&..&'.&9++')+'9..&..&9P'P%Q:%$P%&%&g.&%O$%((++'/+'9P+U)'8$$//)#)*)**++';$P*'$'$$''$'O8#P$P#R$(P44/2/)/))P8Q//)#O)**55##2#9//))/))*)P#)*O*P8**##))**W#933&..&9V..&:%%P$.O$$P:%%P%&%P&&%&O%$(P%P(S$$g11+)+'9O''R++'*'$'$$))*#)**##++''+''$$''$#'$$((P$Q#P('($#R$#(O..&&.&&%%Q9O&&%%&%%$(&.%(P((.O&P%(&&%$&$%gP8$(##P(%(P%%(O#9g.'nT%$&$%($''$#'#$##g&%.g$$g$#%($##P$Oj(#%#j##$k&&n9O&&%(&($##OgO(Qg&g((O(g#(i((O9k9i("
def result := mkRes 24 mask raw
theorem ok : Ok 24 mask raw := ok_of 24 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B4
