import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 13 8 7 WidthRun13B8.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+'P$'8)''$$*//)#))**#';$$Q*'$$*P$9#8P*$#9$$#<..&'&9$.&:%O&&%'P$('8*'$8#&&%&%8$(P$%g(#%8PhO$($(Qm'8)''$8P9O(O$*$$#(#))*#*#9''$9#(O$$#$(#8$$#(#:P#(Q(#=//)2))*8/):P))*#*8#@))*9P**##*#T;V?&;%%$O%&%9(%8$O((#&&%#%$(g%;#(P$(%(h%0#(j%%g(Q(m'8*'$8(O$$Q#$8#$(#8**#<'$9(P$$##(#T;((T?%;((P0P#Q#(8hO(#(i%0#(#iPE(U?&&%$%$jP((##$g#(#9((O;%%(#(Q((l(mH%%(9U#:(gD("
def result := mkRes 13 mask raw
theorem ok : Ok 13 mask raw := ok_of 13 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B7
