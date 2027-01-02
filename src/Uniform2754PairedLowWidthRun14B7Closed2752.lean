import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 14 8 7 WidthRun14B8.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+R9)''$$*//)#))**#+':$8'8*'$8#O$9#8P*$*P$$#<..&'&9$.&:%&%&&%'P$('8*'$8#&&%&8%%(P$%g(#%:i&%$(%(P%%#((i'8)''$8P9R$*$$((#))*#*#9''$9((Q#$(#8$$(8#R##R((O;//)2)8**P9*8))*#)**#@))**)**O*8#*#9O#<V?&;%%$O%&%P(%8$%%((#&&%#%$(g%;((Q(%(hO(9S#(i((l'8*'$9P$Q($'$#$(#8**#<'$:P$$##(#T;((T?&%:((#%;#Q#(8hO(#(iP9Q0g;(#^o&%$%$kQ##$%(#(#9((#<jQ((uH%%((%(T8P((#<X"
def result := mkRes 14 mask raw
theorem ok : Ok 14 mask raw := ok_of 14 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B7
