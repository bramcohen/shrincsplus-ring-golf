import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 12 8 8 WidthRun12B9.result
def mask : Nat := eval% MaskColumns.decMask "++'/'9$P9$O''$)P$#)8#)**##';$$P$*'$$#O$:#R#$#9$$#<.&&'&&%&$&;%%P%$%%(g''$#$8(#&&%9(gP(%$(g%%($((hP#(j(l''$)''$$Q'$$(O$$(*O#8*8#*#9$;R(#$#Q(#<V?)8#))**Q8*R*#*#B))*9P**#<W#F&&%&%&%%(P9($#%%($%$hO$#%(R0%0$R(#(i0(lV?''$*'$8Q9((#$$(#$#9**#<$$(($R(#<(UH%%0%8#(R0(#800#<%%T00T(mMk$(%((Q(($i((l?$(TMt(8Q00"
def result := mkRes 12 mask raw
theorem ok : Ok 12 mask raw := ok_of 12 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B8
