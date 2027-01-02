import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 26 9 9 WidthRun26B10.result
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P+R9)''$'$)/)#)8**++';$'8*'$8*O$'Q#P$P#O$9#9..&'&:P>%$O%%$'8#'$9&;%%P%$&%%$Q9($(P(%g(#%%(($(h'8)''$8P9P$'$*$$($#))*#*#9''$;(P#$((##$$($8#R#$#R#<)/)#)8**/O:O))*#)**#@))**)*8#*O#*#9)*T**#<V&;%8V%&%$%8$(&O#%$$(#P;$P(%$((#%%0%O#Q(#%(hOg(i'8*'$9P$R$'$#$$(##**##*#9''$:(#$$(#$#9P(T##(Q((O;&&%;(%R0P%((0(#8P#%S0%8#gOg(i00#<0(T(#o$&$8(Qg$(($g#$#9($#<g$(%((O((#k$P;(U?%g(%(8O%0Q##(0##(j(nO(Qg"
def result := mkRes 26 mask raw
theorem ok : Ok 26 mask raw := ok_of 26 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B9
