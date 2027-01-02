import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 18 8 5 WidthRun18B6.result
def mask : Nat := eval% MaskColumns.decMask "11+/+9'+;'Q')P8/82/)9++'+8'8P)+'8$';$O++R8''$$'$8#.8+..&8P9R&'&9%++'*'9$..&<P'P%$&&%&8%Q&%&%%$(O%8$((#++')':P?)O$8)8#)*8#';$8P*'$8(O$9($#T##$$(($(#8/82/)9P)R)/)#))*822##2#9//):**))*#)*8#P:#Q#*#9**#S..&<V8%P%%$O&$&%%$Q9%8O%%&%%$(&%:(P&%$%$((#%%(($(h++')':P;$''$*'$9))*#**#8':$9O$#$$(##'$:P$$(#$#9O##(Q&;%8O%&%Q<((#&&%(%$P%;O(P(%(hO(9#R#(i0(g;..&$i$g&%&%P%&$(%$h$$(#$#9&&h$g#g(#$#9jQ$(#<(U&&%%&%%$(Q8(8%%((0(#8P#(iP(0(Q0##(i((O;O"
def result := mkRes 18 mask raw
theorem ok : Ok 18 mask raw := ok_of 18 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B5
