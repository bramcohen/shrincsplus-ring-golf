import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 25 8 4 WidthRun25B5.result
def mask : Nat := eval% MaskColumns.decMask "11+/1+9P+R+O/++'844/2/)/))11+:''P)+'9++''Q$T$R'$O#33.+.9&P:&&..&'.&9++')+'9.:&9O&'U:%$TgP%&%%$(+8/+'9P9R')'8$$//)#/*)**++''+'8$P*'$'$O'$'O8(++$$P((''R##44/2/)/))P:O//)#/))*)552#2#9//))/)9P#)*)**P8*9))**P##R#P33.9&8O&O&9..&:%%P$.T;Q%&%&%%&&%&O%$(..&%Q$&&%O$$(#11+)+'9P'R++'*'$'$$)/*#)**##11''+''$$++$#'$$(O''$Q(''$('($##Q$#(O..&&.&&%%V&&%%&%8(..%$P(Q&P8&&%$P((P9((#P(%iO(Ok.'i&PkO%$&$%($'+$#'#$##g&%.g$$g$#&($##..$$&$Pg$#%#(P%(#$#9g&&i%Q9O&&k(P#&((gOg&g((k(gO((%(#Rh9%%##("
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 1)) (K mask raw 6 1)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B4
