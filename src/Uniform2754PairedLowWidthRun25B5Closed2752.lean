import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 25 8 5 WidthRun25B6.result
def mask : Nat := eval% MaskColumns.decMask "11+/+:P?/O'+'/82/8))+;'+'P)+'9O'+'T'+U:$.8+.E&'.&9++')+'9..&.8&8P'.&B..S%&;%%$++'/++'8P+R'O)'9$)/)#)8**++'?*P$$P9$R$'$R$;(/82//)8P9R)#):28#2#9//))/)<#)8**P9*Q**)*T9##..&.8&8V@.&$Q%&A%P%%O%&8%Q&%&%8$O%:$(++')+'9P'R9*'8$$))*#)*9++'>$#'$9P$U($8(($;(##..&B%Q%<P$&P$P&8O%P;$%;(8P(%$R(O(k'.iP&P%i$&g$8'$#$$(##h%&%8$%%$#%$(8h$T(#$((##Q(#9&<%&<%O%g(%%(8%8#%(8l00h(g((##P(0(#R#(#90("
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 1)) (K mask raw 6 1)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B5
