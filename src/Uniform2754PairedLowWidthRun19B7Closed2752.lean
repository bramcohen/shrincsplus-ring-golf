import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 19 8 7 WidthRun19B8.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9R')'9$//)#)8**++';$P*P$*''$'8$$#O'$'$$#P$8#9..&+..&8P?'O%%$'8*''$8&;%%Q$&%%$P%9(gP$%g(#%%(($(h++')''$'$';R$*$9#))*#)**##''$''$8(P#$8##$$($8#Q$#$#R#<//)2)9*P;*))*#)*8##2#<):*8P*#*#9P8Q**##V;&;%&%T8O%;(P(&$$(Q;Q(%$((#%%0%OhO((%(Rg(i'+')''$8';R$#$8(#**##*#9''$:(#$$(#$#9P(T##(Q((O;&&%;(S0O%%((%(#gP#P8O0%8#gOg(i00#<0(T(#o$&%$$l$(i#$g8$$##(#j$(%(P$$#k$(l(U?h9((#%&00%(#8(%##(#Q(O;gO(Q(("
def result := mkRes 19 mask raw
theorem ok : Ok 19 mask raw := ok_of 19 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B7
