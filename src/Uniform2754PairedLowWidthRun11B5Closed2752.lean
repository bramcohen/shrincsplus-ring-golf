import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 11 8 5 WidthRun11B6.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9R')''$'$//)#)8*#+':$'$P*P$#''$'$$#8P9Q$8(#9..&+&.&&%P9%O&8'P%('8*'$8(&;%%Q$&%$(#%:gO&O$%(h%%(8i+'')''$'$';$8O$*$$($#))*#**#8''$'$$($Q#P##$$($((#R#(#Q(#<//)2)9*P:**)8#)**##22#<)8*)**Q*#*#9*8U#<*#=&;%%$O%R(&%:($#&&%(%$((O%:S(%((g%%(9hP#(i((l'8)''$8P$'$8(O$#$$(##**##*#9''$9P$$(#(#R#<$(T?&&%9($#%;#(P(9#8P#(i%0(9R#k(#=Vq$g$(Oi$(j#(#9$(#<%%hQ((g;nH%%00%(R(9P((#<X"
def result := mkRes 11 mask raw
theorem ok : Ok 11 mask raw := ok_of 11 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B5
