import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 13 8 9 WidthRun13B10.result
def mask : Nat := eval% MaskColumns.decMask "++')'9$+':$O''$*P$#)8#)**##''$'$'$$Q#$$(##$$($(*#8'$$#$#9$$#<&8'&&%%$P9R%$%$(g''$#$Og&%:((P$(%(h%%(9hP#(i((l''$)$$($Q9P$$(#$(#8**##*#9$$($($S#(#9((#<$U?)8#)*8Q*R*)*#*#B)*9Q**#<VH&&%90$(&%:($#%%((0(hP#$T%0T#(i0(l(U?''$*$8(Q9(##$$(#(#B$$(8Q((#<VH%%0%0$#gO((0(#8((#<V0UnMk$($(Rg8q?(mMC0%O(R("
def result := mkRes 13 mask raw
theorem ok : Ok 13 mask raw := ok_of 13 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B9
