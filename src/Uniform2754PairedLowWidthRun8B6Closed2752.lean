import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 8 8 6 WidthRun8B7.result
def mask : Nat := eval% MaskColumns.decMask "++'/'+''$P+''$O'8)P$#)8#)**##'9$'($P$*$$(##$9($#8'O#$#9$(#<.&&'&&%&$&;%%(O%$%%(g''$#$$((#&%:#R(%(#8%%($#T#(i(#='8)''$$P$'$'(O$8*$$#8))*#*#9$9($R(#(#9((#<$U?/))2))**#):*R*#**h?))*9P**#<VH&&%&%&0%(&%:($#%%0$0$hO$#%(R0%(S(#(i0#=((u''$*'$8Q9((#$$(#$(h**#<$$(8Q((#<(mH%%0%0%#(P(0((#800#<W#=(UMk$(%$R(9P((l?((TMs0#((Q0("
def result := mkRes 8 mask raw
theorem ok : Ok 8 mask raw := ok_of 8 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B6
