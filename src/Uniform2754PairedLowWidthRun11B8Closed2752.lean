import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 11 8 8 WidthRun11B9.result
def mask : Nat := eval% MaskColumns.decMask "++'/'9$P9$O''$)P$#)8#)**##''$'$'$$Q*$$(##$9(*#8'O#$#9$$#<&8'&&%&$P9%%P%$%%(g''$#$8g&&%9((Q(%(h%%(g(hP#(i((l''$)$'$$Q'$$(O$$(#O#8*8#*#9$$($($S#(#9((#<$U?)8#)*8Q*R*)*#*#B))*8Q**#<VH&&%&%%0$(&%:($#%%($0(hO$#$S(%0T#(i0(l(U?''$*$8(Q9(##$$(#$#9**#<$$(8Q((#<VH%%0%0%#gO(0((#80(#<(0T0(TnMk$(%(R(9P(m?(mMtO(Q0("
def result := mkRes 11 mask raw
theorem ok : Ok 11 mask raw := ok_of 11 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B8
