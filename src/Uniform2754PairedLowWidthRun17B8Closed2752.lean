import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowWidthRun17B9Closed2752
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := stage Profile17B9.data 17 8 8 WidthRun17B9.result
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P+'Q9)''$8)/)#))**#';$8P*'$8#O$9#8P*$*P$$##(#9..&'&9$.&:%&%&&%$P$('8#'$8(&&%&8%%$P$&g(#%:gO&%$(%((g%%(8i'8)''$8P9P$'$*$$((#))*#*#9''$9($Q#$(#8$$(9S#(#9((#<//)#))*8/):P))*#)**#@))**)**O**##*#9ZD&;%%$O%S%8$%%((#&&%#%$Q%:P%8(%((gO(9hP#(i((l'8*'$9O$$Q($O#$((##**#<''$9(O$$##(#9V((OD%;($U(P(9#8P#(iP9Rl(#=w&&%$%$$(iPh$g#(#9((#<jQ((g;VH%%((%(T8P((#<X"
def result := mkRes 17 mask raw
theorem ok : Ok 17 mask raw := ok_of 17 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B8
