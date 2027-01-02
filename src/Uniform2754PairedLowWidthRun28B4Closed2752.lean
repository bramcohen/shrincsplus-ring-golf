import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 28 9 4 WidthRun28B5.result
def mask : Nat := eval% MaskColumns.decMask "11+/1+9P+U/+8''44/2/)/))11+:''P)+'P++'+O9P'Y$$33.+3.9P.R8&'.&9+1+)+'933.9&8.8'.&R&&Q%T%R&%&g+1+/++'81O:O++')+'8$//)#/))**++''+'9P*P$$P9$R$'$'O''$P$##44/2/8))P:O//)#/))*)552#2#2##/8)/)9O)#/*)**P:R*)**##))*S33.:&&S&8..&&.&8%P$P%Q&P8T%%Q8%R%&%&$$&&%P%((11+)1'+''P'R++'*+''$$//)#)**##11''+''$'++'*'$O$P8$9''$$P#(U#..&&.&9U%O%%&%9O&$P$$P9%8O%%&%%g&&R((P$&$Rg%((g33.'g.gPhPg&$.$&$$++$#'($##i.&&$$h#&$$((P$Rg$#&($##P(%#h..&&g9V&h&%%((&&%#&(%k9g&&%(&(%##P%O(Qh#R(#%"
def result := mkRes 28 mask raw
theorem ok : Ok 28 mask raw := ok_of 28 mask raw (hf := M (M (M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 1)) (K mask raw 6 1)) (K mask raw 7 1)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B4
