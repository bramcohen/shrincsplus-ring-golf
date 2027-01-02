import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 14 8 6 WidthRun14B7.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9'8O')''$'$//)#)8**++'9$'$P*P$#''$'$$(R:#O$9#9..&+&.&8P;%&8'O%%$'8*''$8&;%%Q$&%%$(&%:((#&&%$%$(g%%(8i+'')''$'$';R$*$$($#))*#**#8''$'$$($Q#P##$$($((#R#(#Q(#<//)2)9*P;*))*#)*8#22#<)8*)*8P*#*#9)*9Q**#<*#=&;%&%T8O%9($(P(%$$(#P9($(&%%(%$(g%%($((hP#(i0(l'8)''$8P9R$#$$((#**##*#9''$9((#$$(#$#9P8R(#<(#=&&%90%(%;((#O((0(#8P#%T%0T#(i((#<V?h$g$$(Pn#$i($#<h9P((#<VH%g9#(O%((0(#8((#<V0("
def result := mkRes 14 mask raw
theorem ok : Ok 14 mask raw := ok_of 14 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B6
