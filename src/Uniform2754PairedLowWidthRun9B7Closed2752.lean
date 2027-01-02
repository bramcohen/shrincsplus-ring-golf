import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 9 8 7 WidthRun9B8.result
def mask : Nat := eval% MaskColumns.decMask "++'/'+''$P9$O''$)P$#)8#)**##''$'$'($Q*$$#8$$($(#9'$$#$Q$(#<.&&'&&%&$&;%%(O%$%%(g''$#$$(g&%:((Q(%(h%%((#T#(i(#=''$)''$$Q'$$(O$$(*O#8*8#*#9$$($($S#(#9((#<$U?)8#))**Q8*R*#*#B))*8Q**#<VH&&%&%%0$O%:((#%%($0(hO$#$S(%(T#(i0#=((u''$*'$$(Q9(##$$(#$#9**#<$$(8Q((#<(mH%%0%0%R(0((P0(#<00U#=(UMk$(%(k9P(m?((TMs0O(Q0("
def result := mkRes 9 mask raw
theorem ok : Ok 9 mask raw := ok_of 9 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B7
