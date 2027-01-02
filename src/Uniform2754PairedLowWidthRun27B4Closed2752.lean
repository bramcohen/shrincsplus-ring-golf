import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 27 9 4 WidthRun27B5.result
def mask : Nat := eval% MaskColumns.decMask "11+/1+9P+U/+8''44/2/)/))11+:''P)+'P++''O8$T$W33.+.9&P;&..&'.&9+1+)+'93.:&8..&'.&S&Q%T%$Q&%&g+8/++'811+9P++')+''$$//)#/))**++''+'8$P*P$Q9$R$'$9''$Q##44/2/8))P:O//)#/))*)552#2#9/8)/)9O)#)*)**P:R*)**##))*S33.9&8V..&&.&8%P$P%Q&P8T%%Q8%%$P%&%&$$&&%O$%((11+)1'+''P'O9++'*+O$$)/)#)**##11''+''$'++'#'$9P8Q''$$P##R(P..&&.&8%X%%&%9O&$P$$P9%8O%$&%%($&&%:(#P(&(%gO$(%((h3.'g.&&Ph.%O.&$.$%$$++$#'($##i.%&$$O$#&$$#(O%$Qh$#%(R(g#i.&&g&%gU&.%$&%%((&&%#&m&i&&%(&(g#Pg((Q(g#R#O"
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (M (M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 1)) (K mask raw 6 1)) (K mask raw 7 1)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B4
