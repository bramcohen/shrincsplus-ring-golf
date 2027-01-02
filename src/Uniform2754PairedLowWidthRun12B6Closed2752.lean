import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 12 8 6 WidthRun12B7.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+R9)''$'$//)#)8*#+':$'$'8*'$8#O$9#8V$$#<..&+&9%.&:%O&&%'P%('8*'$8(&&%&%&%%Q$%g(#%:gO&%$(%(h%g(j'8)''$'$P9$8O$*$$($#))*#**#8''$9($Q#$(#8$$($(T#(#9(#=//)2)8**P9*8))*#)**#82#<))**)**P**#*#9**#<V?&;%%$O%&%Q%;((#&&%(%$P%;S(%(h%0#(#R%(#(i(m'8*''$8P$'$8($'$#$$(##**#<'$:P$$##(#T;((T?&%:($#%;#(P(9#8P#(i%0(9RgD(Uo&%$h(iO$P$g#(#9((#<%%hQ((l(mH%%((%(T8P((#<X"
def result := mkRes 12 mask raw
theorem ok : Ok 12 mask raw := ok_of 12 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B6
