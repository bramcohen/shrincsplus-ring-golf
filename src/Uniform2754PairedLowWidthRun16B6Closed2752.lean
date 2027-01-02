import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 16 8 6 WidthRun16B7.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9'8O')'9$//)#)9*++';$P)P$$''$'8$$#O'$'$$#P$8*#8..&+..&8P.&='O%&$'8*''$8&;%&Q$&%%gO%9(gP$%$((#%%(($(h++')'9$';$Q$*$9())*#)**##''$'$'$$(P#$8##$$($8#Q$#$#R#<//)2/)8*P;*)8#)*8#22#<);*8O*#**#8P9P**##*iQ;&;%&%X%;(P$&%$$Q;Q$%$((#%%0%0$hO((%(Q(l'+')'8$$';$Q$#$8(#*8#*#9''$:(#$$(#$#9P8S#<(m&&%;$S0%(%%0(%$#gO$#%(hO0%0%#gOg(i0(#<V?h$&g$l$$h(#$(#8$$##(#j$(%(P$$#k$m(#x9((#%%00%0#800##(#9((O;%0O(Q(("
def result := mkRes 16 mask raw
theorem ok : Ok 16 mask raw := ok_of 16 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B6
