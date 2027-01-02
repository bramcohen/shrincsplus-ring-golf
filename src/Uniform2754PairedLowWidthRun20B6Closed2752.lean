import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 20 8 6 WidthRun20B7.result
def mask : Nat := eval% MaskColumns.decMask "+8/+9'P9'Q')+'9//)#/)8*++'+8'8P)'9$';$8P$'$8#O$9#8.8+..&8O&.R&O'&9%++'*'8$$..&?$O%%$O%&%T$&%%$(&%O%$((#++')':P>$*O$8)8#)*8#';$8O$*'$8(P9((#P($((##$$(8#9//)2/)9P)R9#))*822#</):*8))*#)**##P:P**#*#9**#<..&G%%O%%$O&$&%%$P%&8%8P$&%%$(%;(8&O(%(8#%%(9h++')':P>$*'$9*)*#*#9'8$'$9O$#$((##'$:#8$$(#$#R#<&&%&8%8Q%@(8P#%$O#P9O(O0(%iO(9hP#(i((m.&$i$h%&h$g$#%$g#$$(#$#9&&%$%$j(#(#9jQ((#<(#m&%%&%8(Q8(8g(#((#8O#OiO((0(P00#<((U"
def result := mkRes 20 mask raw
theorem ok : Ok 20 mask raw := ok_of 20 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B6
