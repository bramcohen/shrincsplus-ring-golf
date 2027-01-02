import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 13 8 6 WidthRun13B7.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9R')''$'$//)#)8**+':$'$P*P$#''$'$$#R9#8$$(*(#9..&+&.&8P;%&8'O%%$'8*'$8(&;%%$O%$&%h&%9g(Q(%((g%%(8i'8)''$'$P9$8O$*$$($#))*#**#8''$9($Q#P##$$($((#R#(#9((#<//)2)9*P:**))*#)*8##2#<)8*)*8P*#*#9*8U#<*#=&;%&%O%Q%$P9($#P(%$((O%:P%8(%((gO(9hP#(i((l'8)''$8P$'$R$#$$(##**##*#9''$9(O$$(#(#9O#T(OD&&%90%(%;((#O(9#8P#(iP9R#k(#=Vq$g$$(P8$h$g#(#9((#<n((g;VH%%0(%(R(9P((#<X"
def result := mkRes 13 mask raw
theorem ok : Ok 13 mask raw := ok_of 13 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B6
