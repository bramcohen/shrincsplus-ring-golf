import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 24 8 9 WidthRun24B10.result
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P+R9)''$8)/)#))**#+':$'$'8*'$8#O$;Q*'O#O$$#$#9..&'&:P>%$O%%$'8#'$8(&;%%$O%$&$%$(P9((#P(%$P%%(($(h'8)''$8P9P$'$*$$($#))*#*#9''$;(P#$((##$$($O#R#$#Q(#<)/)#)8**P:P)*#)**#@))**)*8#**##*#9O*U#<*#=&;%8O%S%O$%%0$(&O#%$$(#P;(&%%(%(8#%%($0(hP#$i%(l'8*'$9P$R$'$#$((##**#<''$9((#$$(#$#9Q(S#<(m&&%90%(%;R((0(#8P#%iO0%0(Rg(i00#<((T?h$%$$((S(8$g#$#9((#<g(($i((#<VH%&0(%((P%(P#8(0#<n00O(Qg"
def result := mkRes 24 mask raw
theorem ok : Ok 24 mask raw := ok_of 24 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B9
