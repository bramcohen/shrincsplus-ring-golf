import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 22 8 8 WidthRun22B9.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9P'+')'9$//)#)8**++';$P*O$$*''$''$8#P$P#R$#9..&'&:P?'O%%$'8*'$9&;%%Q$&%%$P%9($(P$%g(#%%(($(h'8)''$'$P9R$*$9#))*#**#8''$'$9(P#O(##$$($8#R#$#R#<//)2)8**P:O))*#)**#82#<)8*)*8P*#*#9P8Q**##V;&;%&%T8O%:$(P(%$$(Q;Q(%$((#%%0%O#Q(#%(hOg(i'8*''$8P9R$#$8(#**##*#9''$:(#$$(#$#9P(T##(Q((O;&&%;(S0O%%((%(#8P#T0%8#gOg(i00#<0(T(#o$&%$$l$(($g#$i($#<g$(%(P$$#k$(l(U?i%%((#%&0(%(#8(%##(#Q(nO(Q(("
def result := mkRes 22 mask raw
theorem ok : Ok 22 mask raw := ok_of 22 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B8
