import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 24 8 6 WidthRun24B7.result
def mask : Nat := eval% MaskColumns.decMask "11+/+;O>')O'8//)#/)9+;'8O')+'Q'<$++R$$''$$'$8#.8+..&.=O&O&'&:++'*':..&<P'Q%&;%8P%&%%gO%9g(++')++'8P?)O$8)8#)*9';$'$P*'$9O$<T(#$$(O(#8/82/)9P)R)/)#)8**22##2#9//)>*#)*9P*U#**#8*8O#9..&<V<%8P$Q$P9%&%P%&%8$O%;Q$P((%%$O(8#++')+'9P?*'$9))*#*8##';$8O$#$8(#P:(($8#$(#8O(#(#9&;%&%O%Q9O90%(&O(O%(Q?(%$(8O0%0(#(#O(#P8%0#k..&$g&%%P%m(%$$(($$(#$#9k$8g(#$(#8P(R$$##(#9((O;&8%g%8O%O%;(g(8#P#%o(8i(#900#S(("
def result := mkRes 24 mask raw
theorem ok : Ok 24 mask raw := ok_of 24 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B6
