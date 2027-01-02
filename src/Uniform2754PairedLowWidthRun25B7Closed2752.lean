import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 25 8 7 WidthRun25B8.result
def mask : Nat := eval% MaskColumns.decMask "+8/+9'P9'Q')+'9//)#/)8*++'++'9P)'9$';$8P$'$8*O$:##.8+..&8O&.R&O'&9%++'*'8$$..&?$P%$O%&8%R$&%%$(Q%$((#++')':P>$*O$8))*#)**##';$8O$#'$8#P9((Q#$((##$$(($#9//)2/)9P)R9#)*922#<//):**))*#)**##P:R#*#9**#S..&<V8%%O%%$O&$&%%$Q9%8O%$&%%$(&%:(8&&%(%(8#%%(Ph++')':P:$$''$#'$9*)*#*#9'8$'$9O$#$((##P9P$$(#$#9O##(Q&&%&8%8P%&%<$%%(8%&%#%(8#%;0((P(%iO((0(#R#(i0(g;&.&$&%8$Oj$$%&$#%$g#$$##$#9&&%$%$$i(#$#9i(Q$$#k(n&%%h$gR0((%%(g(#8Og(iO((%(R##(i0(O;(("
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B7
