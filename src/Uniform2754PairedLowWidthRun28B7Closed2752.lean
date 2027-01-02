import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 28 9 7 WidthRun28B8.result
def mask : Nat := eval% MaskColumns.decMask "+1+/+9'+=P')+'9//)#/)9++'+8'8P)+'8$+':$P+'$O'$$''$O$8#.8+..&8P9P&.&'&:++'*'9$..&<P$P%$&;%R$&%%gO%8g((++')':P>$*O$8))*#)*8#';$8O$*'$S;#P(P##$$(O(#8//)2/)9P)R9#))*822#<//):**))*#)**##P*U#*#9**#S..&<V8%%O%8O&$&%%$$P9%8O%$&%8$P;(P$%$%((%%$(%((g++')':P>$*'$9*)*#*#9';$8O$#$8##P9((#$$(#$#9Q(Q&;%8O%S%O90$(P#%$$((&O;$%8(%(8#O00O#8Og%iO#k..&$i$P%&%j$#%$$(($$(#$#9k$(h(#$#9P($i$$##(i((O;&8%&%hO%S%%((%(#8P#0l0%0(8i(k#S((O;("
def result := mkRes 28 mask raw
theorem ok : Ok 28 mask raw := ok_of 28 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B7
