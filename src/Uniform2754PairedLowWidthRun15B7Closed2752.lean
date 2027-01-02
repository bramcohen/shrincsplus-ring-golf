import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 15 8 7 WidthRun15B8.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+R9)''$'$//)#)8*#+':$'$'8*'$8#O$9#8V$$(#$#9..&'&9%P;%&&%'O%%$'8*'$8(&;%%P%$&g(#&%9gQ$(%((g%%(8i'8)''$8P9R$*$$($#))*#**#8''$9($Q#$(#8$$($(T#(#9((#<//)2)8**P9*8))*#)**#@))**)**P**#*#9*W#<*#=&;%%$O%S%O9((#&O(%$Q%:P%8(%((gO(9hP#(i((l'8*''$8P$'$8($'$#$$(##**##*#9''$9(O$$(#(#9O#T(O;(#=&&%9($#%;((P(9#8P#(iP9R#k(#=(m?h$%$$(Th$g#(#9((#<jQ((g;VH%%((%(T8P((#<X"
def result := mkRes 15 mask raw
theorem ok : Ok 15 mask raw := ok_of 15 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B7
