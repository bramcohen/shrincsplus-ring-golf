import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 15 8 6 WidthRun15B7.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9'8O')'9$//)#)8**++';$P*O$$*''$'$P#P$'$$#O$9#9..&+..&8P?'O%%$'8*''$8&;%%Q$&%%$(O%9((#P$%$P%%(9h++')''$'$';R$*$9#))*#)**##''$'$9(P#O(##$$($($#R#$#Q(#<//)2/)8*P;*)8#)*8#22#<):*8P*#*#9)*9Q**#<*#=&;%&%T8O%90%(P(%$$(#P90%(P(%$((#%%(%((hP#(i%(l'+')''$8';R$#$8(#**##*#9''$9((#$$(#$#9P8S#<(#=&&%;(&%:0O%%((0(#8P#%S0%0Sg(i0(#<(U?h$&%$$gO9$(i#$i$$#<g(($i$(#<(V#x9((#%%00%(#8(0#<((T00T("
def result := mkRes 15 mask raw
theorem ok : Ok 15 mask raw := ok_of 15 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B6
