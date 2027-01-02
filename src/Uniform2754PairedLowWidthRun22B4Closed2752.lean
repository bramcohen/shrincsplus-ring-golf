import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 22 8 4 WidthRun22B5.result
def mask : Nat := eval% MaskColumns.decMask "11+/1+8'P;'+8)+'9/4/2/)91+:'8++')+'S:$$Q+U'$$##33.+.8&&P:O..&'.&9++')+''$'..&..&9P'P%%P9%gP%&%&O&&%Og(#++'/+'9P+U)'8$$//)#)*)**++':$$P*'$9''$$P(#T#R$((O44/2/)/))P)O9//)#P**25##2#9//))/))**P#)**##P*R))*#)#T*#9..&..&9P&V8%8P$&%&$$P:%%P%&%%$$&&%Q((P$&$R$$%((g11')+'9P'R++'*'$'$$))*#)#*##++':$$''$#'$$##P$U#$#(Q(P9..&9%8V&&%%&%%((P(&$S%&%%$Q(&(%g&%0%%((P&((%i%%#n'.&&kP$$O%(&$$g''$#$#(##..h$%(h$#%#(hO(j%%(#$#9i(l:$$R%%O&&$g((##O(#%iOiR(h9P($Qg##(R$"
def result := mkRes 22 mask raw
theorem ok : Ok 22 mask raw := ok_of 22 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B4
