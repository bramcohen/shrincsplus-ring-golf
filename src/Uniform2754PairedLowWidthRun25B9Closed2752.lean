import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 25 8 9 WidthRun25B10.result
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P+R9)''$'$)/)#)8**++';$'8*'$8*O$'$9#P*'O#O$O$#9..&'&:P>%$O%%$'8#'$9&;%%P%$&$%$(P9(gP(%$((#%%(($(h'8)''$8P9P$'$*$$($#))*#*#9''$;(P#$((##$$($O#R#$#Q(#<)/)#)8**P:P)*#)**#@))**)*8#*8#*#9X#<*#=&;%8V%&%$%8$(&O#%$$(#P;(P(%$((#%%($%(hP#Tg(i'8*'$9P$R$'$#$$(##**#<''$:(#$$(#$#9Q(S#<((T&&%;(%;0Q((0(#8P#%iO0%%0#gOg(i00#<0(T?h$%$8(T(($g#$#9((#<g(($(P((#<W#F%&0(%(8O%(P#8(0#<n00O(Qg"
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 3)) (K mask raw 4 3)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B9
