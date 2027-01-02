import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 27 9 7 WidthRun27B8.result
def mask : Nat := eval% MaskColumns.decMask "+8/+9'P;P')+'9//)#/)8*++'+8'8P)+'8$';$8+O$'$9''$Q*#.8+..&8P9P&.&'&:++'*'8$$..&<P$P%$&;%R$&%%gO%8g(#++')':P>$*O$8))*#)*8#';$8O$#'$8(P9($#P(P##$$(O(#8//)2/)9P)R9#)*922#<//):**))*#)**##P*U#*#9**#S..&<V8%%O%8O&$&%%$$P9%8O%$&%%$$P:$(P(%$$((%%(O((g++')':P>$*'$9*)*#*#9'8$'$9O$#$8##P9(O$$(#$#9O##(Q&;%8O%S<0((%&%#%$$O&O90%(%8(%(8#O((0(#8P#0i%0m.&$i$P%&%P%&$#%$$g$$(#$#9k$(h(#$#9i$i$$##(i((O;&&%%&%iU%%(g(#8Q(k00%((Og##(i00T(("
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B7
