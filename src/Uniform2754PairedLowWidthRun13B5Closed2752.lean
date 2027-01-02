import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 13 8 5 WidthRun13B6.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9'8O')'9$//)#)8**++'9$'$P)P$*''$'$'($#O'$'$$#O$9#9..&+..&8P.&9%&8'O%%$'8*''$8&;%%Q$&%%$(&%:((#&&%$%$P%%(9h++')''$'$';R$*$9#))*#)**##''$'$$($Q#P##$$($($#Q$#$#Q(#<//)2/)8*P;*)8#)*8#22#<):*8P*#**#8)*9#9**##V;&;%&%T8O%90$(P$O$(#P9(%(P$%$((#%%(%((hP8i%(l++')''$8';R$*$8(#*8#*#9''$9((#$8#$#9O(8S#<(#=&&%90%(&%:(%#%%0(0(#8O$#%S0%0S(#(i0(#<V?h$&%$$gOi(h(#$i$$##(#j(($i$(#<(V#x9((#%%08(#8(0#<((T00T("
def result := mkRes 13 mask raw
theorem ok : Ok 13 mask raw := ok_of 13 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B5
