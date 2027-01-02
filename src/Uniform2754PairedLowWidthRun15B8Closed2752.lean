import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 15 8 8 WidthRun15B9.result
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P+'9$'8)O$$#)/)#)*8#';$$Q*'$$*P$9#8P#$#9$$#<..&'&9$&;%Q%$%8$(''$#'$8#&&%&%8$(P$%g(#%%gOhP($(Qm'8)''$$(O$'R$8*$$#(#))*#*#9'$:#(#$8#$#9O#(#T#(Q(#=)/)#))*8);R*#**#A))*9P**##*iQ;V?&&%&8%%$Q%9(%8$O((#%&%#%((g%;((P$#%(h%0#(j%%g(Q(m'8*'$8(O$$Q#$8#$(#8**#<$:(R##(#T;((T?%;((P0P#O00##(i%%(Oi%0#(8P0OE(U?&&%(%$j$O((##$%h#9((O;%%(#(Q((l(mH%%(9R#O#:(gD(("
def result := mkRes 15 mask raw
theorem ok : Ok 15 mask raw := ok_of 15 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B8
