import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 20 8 8 WidthRun20B9.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+R9)''$'$//)#)8**++'9$'$'8*'$8#O$'$T$'O#O$$*$#9..&'&:P>%'O%%$'8*'$9&;%%P%$&%%$(P9((#P(%$(g%%(9h'8)''$8P9R$*$$($#))*#**#8''$;Q#$((##$$($((#R#$#Q(#<//)2)8**P:O))*#)**#@)8*)*8P*#*#9)*T**#<*#=&;%8X%90$(P(%$$(#P90%(P(%$((#%%($0(hP#$i%(l'8*''$8P$'$:'$#$$(##**##*#9''$9((#$$(#$#9Q(S#<(#=&&%90%(%;R((0(#8P#%S0%0Sg(i0(#<(U?h$%$8(S(8$g#$#9($#<g(($i((#<W#F%g(%(8O%(P#8((#<V00Tg"
def result := mkRes 20 mask raw
theorem ok : Ok 20 mask raw := ok_of 20 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B8
