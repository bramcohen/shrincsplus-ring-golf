import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 16 8 7 WidthRun16B8.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+R'O)''$'$//)#)8**++'9$'$+''*'$8#''$'$$(R:#O$$*$#9..&'&:P;%&8'O%%$'8*'$8(&;%%$O%$&h(&%9g(#&&%(%((g%%(8i'8)''$'$P9$8O$*$$($#))*#**#8''$9($Q#$((##$$($((#R#(#Q(#<//)2)8**P:O))*#)**#82#<)8*)*8P*#*#9)*T**#<*#=&;%%$X%9($#P(%$$(Q9($O%%(%((g%%(9hP#(i0(l'8*''$8P$'$R$#$$(##**##*#9''$9(O$$(#$#9Q(R(#<(#=&&%90%(%;((#O((0(#8P#$iP00(S#(i((#<V?h$g$((R$h$g#$#9($#<h9P((#<VH%g(%(Q%((0Q((#<V0("
def result := mkRes 16 mask raw
theorem ok : Ok 16 mask raw := ok_of 16 mask raw (hf := M (M (K mask raw 0 1) (K mask raw 1 3)) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B7
