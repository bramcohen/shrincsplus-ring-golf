import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 19 8 8 WidthRun19B9.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+R9)''$'$//)#)8*#+':$'$'8*'$8#O$'$$(R:#O$$*$#9..&'&:P;%&&%'O%%$'8*'$8(&;%%$O%$&h(&%9g(#&&%(%((g%%(8i'8)''$8P9R$*$$($#))*#*#9''$9($Q#$((##$$($((#R#(#Q(#<//)2)8**P:O))*#)**#@))**)*8O**#*#9*W#<*#=&;%%$U8&%9($(&O#%$$(#P9($(&%%(%((g%%($((hP#(i%(l'8*''$8P$'$:'$#$$(##**##*#9''$9(O$$(#$#9Q(R(#<(#=&&%90%(%;(8O((0(#8P#$iP00(S#(i0(#<(U?h$%$$((Sg#$g#$#9((#<h($i((#<VH%&((%(Q%O0Q((#<V00T("
def result := mkRes 19 mask raw
theorem ok : Ok 19 mask raw := ok_of 19 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B8
