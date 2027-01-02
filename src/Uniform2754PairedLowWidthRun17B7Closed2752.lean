import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowWidthRun17B8Closed2752
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := stage Profile17B7.data 17 8 7 WidthRun17B8.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9R')''$'$//)#)8**++'9$'$P*P$#''$'$$(R$'$$#O$9#9..&+&:P;%&8'O%%$'8*'$9&;%%Q$&%%$(O%9((#P$%$(g%%(9h'8)''$'$P9$8O$*$$($#))*#**#8''$'$9Q#O(##$$($((#R#$#Q(#<//)2)8**P:O))*#)**#82#<)8*)*8P*#*#9)*9Q**#<*#=&;%&%T8O%90$(P(%$$(#P90$(P(%$((#%%($0(hP#(i%(l'8*''$8P8$R$#$$(##**##*#9''$9((#$$(#$#9P8S#<(#=&&%90%(%;($P((0(#8P#%S0%0Sg(i0(#<(U?h$&%$$(P8$((#h#$#9($#<g(($i((#<W#x(%$((#%%(O(#8(0#<((T00T("
def result := mkRes 17 mask raw
theorem ok : Ok 17 mask raw := ok_of 17 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B7
