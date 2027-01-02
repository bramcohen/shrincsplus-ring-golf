import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 16 8 5 WidthRun16B6.result
def mask : Nat := eval% MaskColumns.decMask "11+/+9'+;'Q')'://)2/)8*++'+'+'8P)'9$';$$*+O$'$8#''$9#8.8+..&8O&.R9'&&%&$++'*'8$$.&:%&%&8$P%$O%&%8$(P$&hO%O%$(g++')'9$P;$''$)O$8)8#)*8#';$8O$*'$8#'$:#(O'$($((##$$(8#9//)2/)9P)R9#))*822#</):*8))*#)**##P9#P**#*#9**#<..&;%&;%Q%%P%$O&$&%%$(O%&%&%%$P$%8((%;#(#P(%((gO(8i++')'9$+':$8''$*'$8())*#*#9''$$'$8('$$#$((##$:(#Q(#(#Q(#<&&%&8%%$P;(%;((#P(%((gP9#(P0(%(#8%0#(#:%%#k(o&$&%%$jQh$#%((##$$(#(#9h$%$(Q(#(#i$#S((ODg%9(8U#g(#(#9O#U(9P0(#<("
def result := mkRes 16 mask raw
theorem ok : Ok 16 mask raw := ok_of 16 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B5
