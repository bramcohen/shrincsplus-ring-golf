import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 23 8 8 WidthRun23B9.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9P'+')'9$//)#)8**++';$P*P$$''$'8$$#P$'$$#R$*#8..&'.&9P?'O%%$'8*'$9&;%8P$&%%gO%9g(P$%g(#%%h(h'8)''$'$P9R$*$9#))*#*8##''$''$8(P#$8##$$($8#R#$#R#<//)2)8**P;*))*#)*8##2#<)8*)*9O*#*#9P8Q**##V;&;%&%T8O%;(P(&$$(Q;$P(%$$(#%%0%O#Q$(%((gOg(i'8*''$8P9R$#$8(#**##*#9''$:(($$(#$#9P(T##(Q((O;&&%;$U(%%((%(#gP#O(gO0%8((Pg0i00#(#:%Ol#o$&%$8kO($g#$g8($##(#9g$(%((O$$##(iV((ODh9((Q0%0P(%##(#i0O;g(8Q((g;("
def result := mkRes 23 mask raw
theorem ok : Ok 23 mask raw := ok_of 23 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B8
