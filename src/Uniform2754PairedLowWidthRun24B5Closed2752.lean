import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 24 8 5 WidthRun24B6.result
def mask : Nat := eval% MaskColumns.decMask "11+/+:P?/O'8/82//)8+;'+'P)+'9O'<Q+U9$$.8+.E&'.&9++')+'9..&.8&8P'.&B..R%%&;%%$++'/++'8P+R9)'9$)/)#)8**++'?*P$$O$'8$R$'$T9(#/82//)8P9P)/)#):28#2#9//))/)<#)*9P9R**)*8#Q9##..&.8&8V<%&%&.&$O&%OA%P%%O%&8%R%&%8$Q9$(++')+'9P'R9*''$8))*#)*8#'+':$'8$#'$9P$U($8(#$8O((##&.&9%&=O%O%<P$&P$P&%:P$P$(%;(8P(%(8#O(P#8.g'.&9P:%i$&g$:#$((##h%&g$$%%$#%(9P$%$R(#$(#8%$O(#9&;%8V%g(%%(8%%0#%m8(8g(i##P9#Q##(#9(("
def result := mkRes 24 mask raw
theorem ok : Ok 24 mask raw := ok_of 24 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B5
