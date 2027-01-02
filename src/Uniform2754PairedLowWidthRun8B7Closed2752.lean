import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 8 8 7 WidthRun8B8.result
def mask : Nat := eval% MaskColumns.decMask "++'/'9$+':$'*''$)O($#)8#)**##''$'$$#$Q*P8$$($#:P#(R#=&8'&&%%$O%&%P(P$%%((#''$#$$(g&%9g(P$(%(h%0#(j%%g;(m''$)$'($Q9P$$(#($#8*8#*#9$$($((S#(#9(#=((T?)8#)*8Q*P#P*#*#B)*9Q**#<*mH&&%&%%($#%;#(P(9hP#$iP9S#(i(mV?''$*$$((O$:#8$$(#(#B$$hQ((#<nH%%0%0(Q0#(#Q((#<W#^Mk$($j%(8#q?nMC00T("
def result := mkRes 8 mask raw
theorem ok : Ok 8 mask raw := ok_of 8 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B7
