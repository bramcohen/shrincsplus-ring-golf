import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B7
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B8.result
def raw := trimStage Profile28B7.data 19 8 7 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9R')'9$//)#)8**++';$P*P$*''$'8$$#O'$'$$#P$8#9..&+..&8P?'O%%$'8*''$8&;%%Q$&%%$P%9(gP$%g(#%%(($(h++')''$'$';R$*$9#))*#)**##''$''$8(P#$8##$$($8#Q$#$#R#<//)2)9*P;*))*#)*8##2#<):*8P*#*#9P8Q**##V;&;%&%T8O%;(P(&$$(Q;Q(%$((#%%0%OhO((%(Rg(i'+')''$8';R$#$8(#**##*#9''$:(#$$(#$#9P(T##(Q((O;&&%;(S0O%%((%(#gP#P8O0%8#gOg(i00#<0(T(#o$&%$$l$(i#$g8$$##(#j$(%(P$$#k$(l(U?h9((#%&00%(#8(%##(#Q(O;gO(Q(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem broadOK : wideTest 19 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 2 := by decide +kernel
theorem part1 : test raw offers 1 2 = true := P f1
private theorem f3 : F mask raw 3 3 := by decide +kernel
theorem part3 : test raw offers 3 3 = true := P f3
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f1) f3) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B7
