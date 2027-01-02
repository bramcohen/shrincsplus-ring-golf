import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 23 8 6 WidthRun23B7.result
def mask : Nat := eval% MaskColumns.decMask "11+/+E')O'8//)#/)9+;'8O')+'Q':$'$P$O'$$''$O$8#.8+..&.&P9R&'&:++'*':..&<P'P%%&;%%$P%&%%gO%8h(++')+'9P?)O$8)8#)*9';$'$P*'$9O$;(P(P(#$$(O(#8/82/)9P)R)/)#)8**22##2#9//)>*#)*8#P*U#*#9**#S..&<V<%8P$&%8$P9%&%O%%&%8$Q80%(P$%$$((%%((%(h++')+'9P>$*'$9))*#**#8';$8O$#$8(#P9(O$$(#$#9O##(Q&;%8O%S<0%(%&%(O$((&O90%$%8(%(8#O(00(#R#(i0(g;..&$kO%k&$(%$$(($$(#$#9k$8g(#$(#8P(R$$#k(m&8%k&%O%8$%%(g(#8P#(i%&00%0(8g##(#900O;(("
def result := mkRes 23 mask raw
theorem ok : Ok 23 mask raw := ok_of 23 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B6
