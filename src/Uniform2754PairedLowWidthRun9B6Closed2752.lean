import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 9 8 6 WidthRun9B7.result
def mask : Nat := eval% MaskColumns.decMask "+8/++''$O'+'9$'8)O$$#//)#))**#';$$Q*'$$#O$:#R#$#9$$#<..&'&&%&$&;%%P%$%%(g''$*'$$(#&&%&%%(gP$%$(g%%($((hP8i((l'8)''$$(O$'$P#$8*$$#(#))*#*#9$;S#$#Q(#(#TE//)2))*8);O#O*#**#A))*9P**#<W#F&&%&%&%%(P9(%#%%0$%$#(P%#%(hO0%0$R(#(i0(lV?'8*'$8P$9((#$8#$(#8**#<$8(8Q(#<(UH%;#(P0%00#800#<%%O(Q0(#(#:(mMl$%$(Q(($(h((l(#=hMz(9P00"
def result := mkRes 9 mask raw
theorem ok : Ok 9 mask raw := ok_of 9 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B6
