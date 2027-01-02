import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 22 8 5 WidthRun22B6.result
def mask : Nat := eval% MaskColumns.decMask "11+/+:P?/O'8/82/)9+;'8P)+'R'<U$';$8.8+.9&P9&Q&'&:++')+'9..&.&.&8P'&@%&%P%P%$O%O%%g++'/++'8P+R9)''$'$)8#))*8+'<$'8*O$8O$'$:P$'P(Q8((#/82//)8P)R)/)#)8**22##2#9//)?#)*9P8S**P##Q8#8..&.8&8PB%&%P$O&%$P9%&%P%&%9O%;$Q&O$(&%:((#++')+'9P?*O$8))*#)**##';$8O$#'$8(P;O$$($((##$$(P#8&;%&%T8O%;(P(P$Q<P(P((%%0%8#(#O%(%iOg(#9..&'g&%%Pn$%$8($8#$(#8l$$%%$#%((##P(T(#(#9$(#S&8%g%8R%:&0(%(8#%%(#On(8g(#0#9O#((Q00#k(("
def result := mkRes 22 mask raw
theorem ok : Ok 22 mask raw := ok_of 22 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B5
