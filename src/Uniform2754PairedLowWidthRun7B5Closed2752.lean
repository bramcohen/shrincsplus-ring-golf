import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 7 8 5 WidthRun7B6.result
def mask : Nat := eval% MaskColumns.decMask "+8/++''$O'+''$O'8)P$#/))#)**##'9$'($Q*$$(##$9(#9'O#$Q$(#<.&&'&&%&$&;%%(O%$%%(g''$*$$(g&%:#(Q$%(#8%0($#R%(#(i(#='8)''$$P$'$$(O$8*O#8))*#*#9$9($R(#(#9((#(#:$OE//)2))**#):*R*#**h?))*9P**#<*#M8&&%&%&0%O%:((#%%0$0$hO%#%(R0%(S(#(i0m0(u'8*'$8P$9(##$8#$(h**#<$$(8R(#<(mH%%0%0%#(O0(0((#800#<W#=(UMk%(%(R(9P((l(#U(TMs0#(R0("
def result := mkRes 7 mask raw
theorem ok : Ok 7 mask raw := ok_of 7 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B5
