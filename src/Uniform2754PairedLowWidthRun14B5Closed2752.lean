import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 14 8 5 WidthRun14B6.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9'8O')'9$//)#/)8*++'+'9$P)P$$';$$#P$'$$*P$9#8.8+..&8O&.&='O%&$++'*''$8&;%%Q$&%%gO%9(gP$%$((#%%h(h++')'9$+':$O''$*P$#))*#)**##''$'$'$$(P*$8(#$;#8'O#$(P$$#<//)2/)8*P;*)8#)*8#22#<);**P*#**#8P9P**##*#T;.&:%&%&S8O%;(P$&O$Q&%%0%Q$O((#%%0%0$hO$(%(Q0l++')'8$$';$Q$*$8(#*8#*#9''$:(#$8#$(#8O(8#R##R((l&&%&%9(&%:0O%%0$0$#gO%#%(hO0%0%R(#(#90(#<V?h$&%$$gO9$(h$#$(#8$$##(#j$(%(Q$#k$m(#x9((#%%00%(#800##(#T;V(("
def result := mkRes 14 mask raw
theorem ok : Ok 14 mask raw := ok_of 14 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B5
