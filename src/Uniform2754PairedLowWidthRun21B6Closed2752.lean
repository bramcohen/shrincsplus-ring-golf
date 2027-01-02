import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 21 8 6 WidthRun21B7.result
def mask : Nat := eval% MaskColumns.decMask "11+/+E')+'9//)#/)9++'+8'8P)'9$';$R$'$8*O$:*#.8+..&.&P9&9.&'&:++'*'9$..&?$P%$O%&8%R$&%%$(Q%$((#++')':P>$*O$8)8#)*8#';$8O$*'$8(P9($#P(P##$$(8#9//)2/)9P)R9#))*822#<//):**))*#)**##P:R#*#9**#<..&<V8%P%8O&$&%%$$P9%8O%$&%%$$&%:($(P(%$((#%%(9h++')':P>$*'$9*)*#*#9'8$'$9O$#$$(##'$:P$$(#$#9O#<&&%&8%8V<(8%&%(%$O#%;0%(P(%(hO(9#R#(i((m.&$i$g&%&%P%&$#%$g#$$(#$#9&&h$(8g(#(#9jQ$(#<o&%%&%jQ0((%%(#0(#8Q(iP(%(P00#k((O;("
def result := mkRes 21 mask raw
theorem ok : Ok 21 mask raw := ok_of 21 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B6
