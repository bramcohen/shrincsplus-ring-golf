import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 16 8 9 WidthRun16B10.result
def mask : Nat := eval% MaskColumns.decMask "++')'9$P;$''$)O$$#)8#)*8#';$$P$*'$$#O$:#P'$#$#9$$#<&8'&&%&$P9%%P%$%%h''$#'$$(#&&%9($(P(%$((#%%($((hPk%(l''$)''$$Q'$9($$(#O#8*8#*#9$;#(P(#$#9$(#(#R$#<(#=)8#)*8Q*R*)*#*#B))*9P**#<W#F&&%&%&%%(P90O%%0$%$#(#O$#%((gO0%8#(P(#$i%0#(j%(l(m''$*'$8Q:(#$$(#$#:*#<$8($(R#<$(T(#F%;((P0%0%#O00#<%%O(Q00#(#:((lMk$(%$(T(#8($g(i?%$O(QMt(9P00##(#K("
def result := mkRes 16 mask raw
theorem ok : Ok 16 mask raw := ok_of 16 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B9
