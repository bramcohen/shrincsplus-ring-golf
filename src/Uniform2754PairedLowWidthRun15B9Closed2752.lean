import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 15 8 9 WidthRun15B10.result
def mask : Nat := eval% MaskColumns.decMask "++')'9$P9$O''$)P$#)8#)**##';$$P$*'$$#O$:#P'$#$#9$$#<&8'&&%&$P9%%P%$%%(g''$#$8(#&&%9(gP(%$(g%%($((hP#(j(l''$)$'$$Q'$9#$$(#O#8**##*#9$;R(#$#Q(#<$$T?)8#)*8Q*R*)*#*#B))*9P**#<VH&&%&%9(P90O%%($%$#(#O$#%(hO0%%$#(P(#(i00#(j%(l(m''$*'$$(Q9(O$$(#$#:*#<$$(($(Q(#<(UH%%0%8#gQ0(#800#<0%O(R0#(#:(mMk$(%((Q(($i((l?%(TMt(#(Q00"
def result := mkRes 15 mask raw
theorem ok : Ok 15 mask raw := ok_of 15 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B9
