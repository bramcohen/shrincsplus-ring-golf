import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 7 8 6 WidthRun7B7.result
def mask : Nat := eval% MaskColumns.decMask "++'/'+''$+':$O''$)P$#)8#)**##''$'$$#$Q*P8$$($#:P#(R#=&8'&&%&$P&%O%(O%$%%((#''$#$$(g&%:#(Q(%(h%0#(j%%g;(m''$)$'($Q'$$P$$(*O#8*8#*#9$$($($S#(#9(#=((T?)82))**Q8*R*#**h?)*9Q**#<*mH&&%&%%($#%;#(P($((hP#$R0(%(R%(k(mV?''$*$$((O$:(##$$(#(#9**#<$$(8Q((#tH%%0%0%Q0(0#(P0(#<V(#M{$($(R(8#9(m?|L00T("
def result := mkRes 7 mask raw
theorem ok : Ok 7 mask raw := ok_of 7 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B6
