import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 21 8 5 WidthRun21B6.result
def mask : Nat := eval% MaskColumns.decMask "11+/+:P?/O'8/82/)9+;'8P)+'R';$T$$';$$*.8+..&.&P9R&'&:++')+'9..&.&:P'Q%&;%8P%Q$O%O%g(++'/++'8P++'<)''$'$)8#))*8';$'$P*'$9O$'$9(P$'O(#'$:(##/82/)9P)R)/)#)8**22##2#9//)?#)*9P*T*#*8##)*9#9..&..&9PB%8P$Q$P9%&%P%&%8$O%;U$(&%9$((#++')+'9P?*'$9))*#)**##';$8O$#$8((P:(#$8#$((#P(($#9&;%8V%&%90%(&O(O%(Q;$P(O(8%%0%0%#gO((%iQ(i..&$i$Pk&g(%$$(($8#$(#8k$8%%$#%((##O(($(#R#(#9((#<&8%jO%O%P%%(g(#8P#Rk((#g(#(#900#T(O;("
def result := mkRes 21 mask raw
theorem ok : Ok 21 mask raw := ok_of 21 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B5
