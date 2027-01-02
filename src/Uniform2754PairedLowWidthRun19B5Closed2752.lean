import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 19 8 5 WidthRun19B6.result
def mask : Nat := eval% MaskColumns.decMask "11+/+:1+<'++'/O'8/82/)9+;'8O')+'Q':$'$++Q'$$':$8#.8+..&.&P9&8O&'&:++')'9$..&<P'P%$&;%R%&%%gO%8i++')':P?)O$8)8#)*8#';$'$P*'$9O$9($#S$(#$:(#8/82/)9P)R)/)#)8**22##2#9//):**))*#)*8#P*U#**#8*8O#9..&<V<%8P$&%8$P9O%P%&%8$&%:($(&&%$%$$(#%%$O(h++')':P?*'$9))*#**#8';$8O$#$8(#P9(##$8#$#9O(#(Q&;%8O%S<($(&&%(P(#%;0%(P(%(8#O(00(#8P#(i%(#<..&$i$g&%&%P%&%(%$((#$$(#$#9&&i(8g(#$#9P9P$$#k(m&&%%&%8(S(8%%(g(#8P#(iO00%(R##(i0(O;(("
def result := mkRes 19 mask raw
theorem ok : Ok 19 mask raw := ok_of 19 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B5
