import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowWidthRun17B10Closed2752
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := stage Profile17B9.data 17 8 9 WidthRun17B10.result
def mask : Nat := eval% MaskColumns.decMask "++')'9$P;$''$)O$$#)8#)*8#';$$Q*'$$#P$9#R#$#9$$#<&8'&&%&$P9%%P%$%%g(''$#'$$(#&&%&%8$(P(%$((#%%($OhO$($(Qm''$)''$$Q'$P($$(#$$#8*)*#*#9'$:#(#$$(#$#9O#(#T<(#=)8#)*8Q*R*)*#*#B))*9P**#<W#F&&%&8%%$P;(%%0$%$((#O$#%((gO:((P(#%(h%0#(j%%g(Q(m''$*'$8Q:(#$$(#$#9**#<$8($(R#<$(T(#F%;((P0P#O00##(i%%U0#(8P0(lMj&$(%$jP(#8($l?%%O(Q(#=Vx%(9R##(#K("
def result := mkRes 17 mask raw
theorem ok : Ok 17 mask raw := ok_of 17 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B9
