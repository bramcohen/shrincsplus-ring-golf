import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 11 8 6 WidthRun11B7.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+'P$'8)''$'*//)#))**#';$$Q*'$R$9#8R*P$$#<..&'&9$.&:%O&&%'P$('8*'$8#&&%&%&%$(P$%g(#%%0%(iO$($(Q(l'8)''$8P9O(O$*$$((#))*#**#8'$:#(Q#$(#8$$#(#:P#(Q(#=//)2)8**/):*8))*#)**#@))*9P*8#*#R#<V?&;%%$O%&%P(%;((#&&%(%$(g%;#(P$(%(h%0#(jP<(m'8*''$$(O$$'$8#$8#$$#8**#<'$9(P$$##(#Q(O;(#F%;((P0P#P0#(8h%%(#(i%0#(#i0(gM?&&%$%$jR##$%(#(#9((#<%%(#(Q(|B%%(9Q0#O#:(#E("
def result := mkRes 11 mask raw
theorem ok : Ok 11 mask raw := ok_of 11 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B6
