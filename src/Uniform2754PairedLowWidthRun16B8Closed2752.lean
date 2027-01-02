import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 16 8 8 WidthRun16B9.result
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P+'9$'8)O$$*)/)#))**#';$8P*'$$*#O$9#8P*$*P$$#<..&'&9$&;%&%O%$P$('8#'$8#&&%&%&%%(P$%g(#%:gO&%$(%(h%%g(i'8)''$8O$'R$O*$$((#))*#*#9''$9((O$$#$#9$$#((T#R((O;//)#))*8);R*#*8#@))*:O**##*iQ;V?&;%%$O%&%Q%8$%%((#&&%#%$(g%;((P$(%((gO(9hP#(i((l'8*'$8(O$$R$8#$(#8**#<'$:P$$##(#T;((T?%;((Y#(8hO(#(iP9Q0l(#mU?&&%$%$kQ##$g#(#9((O;h#(Q((g;nH%%((%(T8P#(g<U(("
def result := mkRes 16 mask raw
theorem ok : Ok 16 mask raw := ok_of 16 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B8
