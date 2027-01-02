import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 19 8 9 WidthRun19B10.result
def mask : Nat := eval% MaskColumns.decMask "++'/+'9P;$'8)O$$*)8#)*8#';$8P*'$$*#O$9#8P#$#9$$##(Q..&'&9$&;%&%O%$%8$(''$#'$8#&&%&%9(P$%g(#%8P#Q$(%((gOl''$)''$$(P'Q:#$$#(#*)*#*#9''$9((#$8#$#9O#((T#R((O;)8#))*8P9R*#**#A))*9P**##*iQ;V?&&%&8%%$Q%9$%8$O((#%&$#%((g%;((P$#%((gO(9hP#(i((l''$*'$8(P$R$8#$(#8**#<$:(R##(#T;((T?%;((P0S0%##(i%%(OiP9Q0l(#mUo&$(%$jP((##$i#:(O;h#(Q((g;VH%%((0(T8P#(gD(("
def result := mkRes 19 mask raw
theorem ok : Ok 19 mask raw := ok_of 19 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B9
