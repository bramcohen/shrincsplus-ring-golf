import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 23 8 5 WidthRun23B6.result
def mask : Nat := eval% MaskColumns.decMask "11+/+:P?/O'8/82/)9+;'+'P)+'9O'<U$+':$8.8+.@&.&O&'.&9++')+'9..&.8&8P'&@%&%.R&%$&:%%g++'/++'8P+R9)''$'$)/)#)8**++'?*O$8O$'U$'$T8((#/82//)8P9P)/)#):22##2#9//))/)<#)*9P9R**)**##Q8#8..&.8&8PB%&%P$O&%Q9%&:%P8O%&%:P%&P$Q8$((++')+'9P'R9*''$8))*#)**##'<$$O$#'$9P<P(O(##$8O(#8&;%&%T8O%;$P$&O$Q<P$P((%%0%8(Q%(%(8#O(9h..&'.&&%%Pn$g$;#$((##i&g$$%%$#%((##P$T(#$#9$$##(Q&;%8P%R%g(g((#%%(#%m8(8g(h#i(9R##(i(("
def result := mkRes 23 mask raw
theorem ok : Ok 23 mask raw := ok_of 23 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B5
