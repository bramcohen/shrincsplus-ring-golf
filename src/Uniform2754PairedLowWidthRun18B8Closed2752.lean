import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 18 8 8 WidthRun18B9.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+R9)''$8//)#))**#+':$'$'8*'$8#O$9(*Q*O#8$$(#$#9..&'&9%P;%&&%'O%g'8*'$8(&;%%$O%$&h(&%9g(#O$(%((g%%(8i'8)''$8P9P$'$*$$((#))*#*#9''$9($Q#$(#8$$($(T#(#9((#<//)#)8**P9*8))*#)**#@))**)**O*8#*#9X#<*#=&;%%$O%S%8$%%($#&&%#%$((O%:($#%8(%((gO(9hP#(i((l'8*'$9P$R$'$#$$(##**#<''$9(O$$##(#9W(O;(#=&&%9($(%;((#O(9#8P#(iP(0(Rl((O;V?h$%$$(Th$g#(#9((#<i8P((g;VH%%((%(T0Q((#<V0("
def result := mkRes 18 mask raw
theorem ok : Ok 18 mask raw := ok_of 18 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B8
