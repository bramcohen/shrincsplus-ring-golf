import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 10 8 7 WidthRun10B8.result
def mask : Nat := eval% MaskColumns.decMask "++'/'+''$P9$O'8)P$#)8#)**##';$$P$*'$$#O$:#R#$#9$$#<.&&'&&%&$&;%%P%$%%(g''$#$8(#&&%9(R(%$(g%%($((hP#(i((l''$)''$$Q'$$(O$8*O#8))*#*#9$;R(#$#Q(#<V?/))#))**#):*R*#**h?))*9P**#<W#F&&%&%&%%(P9($#%%0$%$hO$#%(R0%0S(#(i0(lV?''$*'$8Q9((#$$(#$#9**#<$$(8R(#<(UH%%0%8#(R0(#800#<%U0(T(UMk$(%$R(9P((l?nMt(8Q0("
def result := mkRes 10 mask raw
theorem ok : Ok 10 mask raw := ok_of 10 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B7
