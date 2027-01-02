import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 20 8 4 WidthRun20B5.result
def mask : Nat := eval% MaskColumns.decMask "11+/+9'P;'++')+'9/8#/)9+;'8O')+''$$P9$T$'$*+'$$O$##33.+.8&&.;&Q&'.&8%++'*+''$$..&&.&8%P'&8g.&:%$(..&%&$P&&%$Oh++')+'9P'U)''$8//)#)**##++'9$8P*'$$((''$:(#Q'($#P(($#9/4/2/)9/8)T)#)*)**25##2#9//))/))**/)*#)**##)O*U#)#R##*i..&&.&9U%&;%%$..&$&%&$Q9%8.&&$&%%$$&&%90(#P$&$$gO((%((O11')+'9++''P$Q*'$9))*#)#*##++'8$9''$#'($##P:R#$#(P$#P9..&9%8V&&%:(#P(&$%gP:(Q(%((g%%(P#8&O#%#9%%g(l$.&&$$i.%%Oh(&$$##''(#$#9..g&$$((g(#%#hP($#9%%##S$o%&%%g&8Q((O((%((gP#%iOh((Qi9%%##(Z(("
def result := mkRes 20 mask raw
theorem ok : Ok 20 mask raw := ok_of 20 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B4
