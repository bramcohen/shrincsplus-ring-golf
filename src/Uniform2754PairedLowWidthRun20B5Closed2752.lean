import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 20 8 5 WidthRun20B6.result
def mask : Nat := eval% MaskColumns.decMask "11+/+:P>'/O'8/82/)9+;'8O')+'S9$'$S'$$':$8#.8+..&.&P9&8O&'&:++')+'9..&<P'Q%&;%%$P%&%%gO%9g(++'/++'8P?)O$8)8#)*9';$'$P*'$9O$;(T(#$:(#8/82/)9P)R)/)#)8**22##2#9//);*)8#)*9P*Q#O*#*8#O*P#9..&<V<%8P$Q$P9O%P%&%8$O%90%(P$O%((%8O$((#++')+'9P?*'$9))*#*8##';$8O$#$8(#P9(O$8#$(#8O(#(#9&;%8O%S<0%(&&%(O%(O%:0%(%8(%$(gO0%0(#8O(#%R0#k..&$i$P%&%P%&%(%$$(($$(#$#9&&i$(h(#$(#8P(S$##(#9((O;&8%&%hO%R(%%(g(#8P#0iO00%(Rg(#900#<(("
def result := mkRes 20 mask raw
theorem ok : Ok 20 mask raw := ok_of 20 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B5
