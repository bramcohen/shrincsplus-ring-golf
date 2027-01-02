import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 14 8 9 WidthRun14B10.result
def mask : Nat := eval% MaskColumns.decMask "++')'9$P9$O''$*P$#)8#)**##''$'8$$Q*'$$##$;#8'O#$#9$$#<&8'&&%&$P9%%P%$%%(g''$#$8(#&&%9(gO$(%((g%%($((hP#(i((l''$)$9Q9(O$$(#O#8**##*#9$$($8S#(#Q(#<V?)8#)*8Q*R*)*#*#B))*8Q**#<VH&&%;(S($#%%((0(hO$#%S0%0S(#(i0(lV?''$*$8(Q9(O$$(#$#:*#<$$(8Q((#<VH%%0%8#gO(00(#800#<(U0UnMk$(%(R(($Q((l?((TMtO(Q00"
def result := mkRes 14 mask raw
theorem ok : Ok 14 mask raw := ok_of 14 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B9
