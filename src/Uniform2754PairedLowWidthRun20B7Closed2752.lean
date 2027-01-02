import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 20 8 7 WidthRun20B8.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9'8O')'9$//)#)8**++';$P*P$$';$$#P$'$$#P$9#8..&+..&8P?'O%%$'8*''$8&;%&Q$&%%gO%9($(P$%g(#%%h(h++')''$'$';R$*'$8#))*#)**##''$'8$$(P#$8##$;#R#$#R#<//)2/)8*P;*)8#)*8#22#<):*9O*#*#9P8Q**##V;&;%&%X%;(P(&O$Q&%9Q$%$$(#%%0%O#Q$(%(hOg(i'+')'8$$';$Q$#$8(#**##*#9''$$'$$(#$8#$#9O(($(R##(#Q(O;&&%;$U(%%0(%$#gO$#%((gO0%8#gO(#%i00#(#:%O<(#o$&g$l$$h(#%(#8$$##(#9g$$%((O$$##(iV((l?h9((W0%##(#9(0n(8Q((g;("
def result := mkRes 20 mask raw
theorem ok : Ok 20 mask raw := ok_of 20 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B7
