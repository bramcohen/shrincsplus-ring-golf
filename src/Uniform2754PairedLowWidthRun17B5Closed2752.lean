import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowWidthRun17B6Closed2752
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := stage Profile17B7.data 17 8 5 WidthRun17B6.result
def mask : Nat := eval% MaskColumns.decMask "11+/+9'+;'Q')+'9/82/)8*++'+8'8P)+'8$';$8+T*''$:##.8+..&8O&.R&O'&9%++'*'8$$..&;%.&&'O%%$&&%&%S&%&%%$(O%$%$((#++')':P;$'8)O$8)8#)*8#';$8O$*'$8(P9((#P(P##$$(8#9/82/)9O))R9#))*822##2#9//)9*8))*#)**##P9#R#*#9**#<..&B%&%O%Q%$O&$&%%$P%&8%%Q$&%%$(%;((#&O(%$P%%(9h++')'9$P:$$''$*'$8())*#**#8'8$'$9O$#$$(##'$9(#8$$(#$#R#<&&%&8%8Q%9$%;((#P(%$S9S(%(h%0#(8h%%g(i((m.&$&%8$h%P$h$(%$(##$$(#$#9&g$%$j(#(#9P8Q((#<(#m&%%g(8Q8O#g(#((#8RiP9P00#<((U"
def result := mkRes 17 mask raw
theorem ok : Ok 17 mask raw := ok_of 17 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B5
