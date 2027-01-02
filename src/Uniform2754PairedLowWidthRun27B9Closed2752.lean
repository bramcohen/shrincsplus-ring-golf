import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 27 9 9 WidthRun27B10.result
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P+R9)''$'$)/)#)8**++';$'8*'$8*O$'Q#P$P#R$#9..&'&:P>%$O%%$'8#'$9&;%8O%$&%%$$P9g(P(%g(#%%(($(h'8)''$8P9P$'$*$9#))*#*#9''$;(P#$((##$$($8#R#$#R#<)/)#)8**/O:O))*#)**#@)8*)*:)*#*#9)*T**#<V&;%&%T8O%:$(P#%$$(Q;$P(%$$(#%%0%O(Q(#%((gOg(i'8*''$8P$'$:'$#$$(##**##*#9''$:(($$(#$#9P(T##(Q((O;&&%;$U(%%((%(#(#P#O(gO0%8((Pg0i00#((Tl#o$&$8(Qg$(($g#$g8($#<g$(%((O$$##(iV((OD%g(%%((P0O0P(0##(#i(nO(Q((O;("
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B9
