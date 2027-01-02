import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 22 8 6 WidthRun22B7.result
def mask : Nat := eval% MaskColumns.decMask "11+/+E')O'8//)#/)9++'+8'8P)+'8$';$O+O$P8''$O$8#.8+..&.&P9&9.&'&:++'*'9$..&<P$P%$&&%&8%Q&%&%%gO%8$((#++')':P>$*O$8)8#)*8#';$'$O$*'$9P9($(P(P##$$(O(#8/82/)9P)R9#)8**22##2#9//):**))*#)*8#P*U#*#9**#S..&<V8%P%8O&$&%8$P9O%O%$&%8$&%:($(&&%$%$((#%%(($(h++')':P>$*'$9))*#**#8';$8O$#$$(##P9((#$$(#$#9O##(Q&;%8O%S<0$(%&%(%$(8%;0%Q(%(8#O((0(#8P#(i0(g;..&$i$&O%&%:&$(%$(8$$(#$#9&&i$(h(#$#9i8P$$#k(m&&%%&%iU%%(g(#8P#(iO00%(R##(i0(O;(("
def result := mkRes 22 mask raw
theorem ok : Ok 22 mask raw := ok_of 22 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B6
