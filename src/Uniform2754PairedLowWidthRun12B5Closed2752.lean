import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 12 8 5 WidthRun12B6.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9'8O')''$'$//)#)8**++'9$'$P)P$#''$'$$(R$'$$#O$9#9..&+&.&8P;%&8'O%%$'8*''$$(&;%%$P$&%%$(&%:#(#&&%$%$(g%%(8i++')''$'$';$8O$*$$($#))*#)**##''$'$$($Q#P##$$($((#R#$#Q(#<//)2)9*P:**)8#)*8#22#<):*8P*#*#9)*9Q**#<*#=&;%&$T%P%9($#P$%$$(O%:($Q(%$(g%%($((hP#(i0(l'8)''$8P8$R$#$$(##*8#*#9''$9(O$$(#$#9P8R(#<(#=&&%90%(%;((#O((0(#8P#%T0(T#(i(#=(m?h$g$$Q8$k#$i$$#<h9P((#<VH%g8(Q%(9P((#<V0U("
def result := mkRes 12 mask raw
theorem ok : Ok 12 mask raw := ok_of 12 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B5
