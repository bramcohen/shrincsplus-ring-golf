import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B7
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun20B8.result
def raw := trimStage Profile28B7.data 20 8 7 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9'8O')'9$//)#)8**++';$P*P$$';$$#P$'$$#P$9#8..&+..&8P?'O%%$'8*''$8&;%&Q$&%%gO%9($(P$%g(#%%h(h++')''$'$';R$*'$8#))*#)**##''$'8$$(P#$8##$;#R#$#R#<//)2/)8*P;*)8#)*8#22#<):*9O*#*#9P8Q**##V;&;%&%X%;(P(&O$Q&%9Q$%$$(#%%0%O#Q$(%(hOg(i'+')'8$$';$Q$#$8(#**##*#9''$$'$$(#$8#$#9O(($(R##(#Q(O;&&%;$U(%%0(%$#gO$#%((gO0%8#gO(#%i00#(#:%O<(#o$&g$l$$h(#%(#8$$##(#9g$$%((O$$##(iV((l?h9((W0%##(#9(0n(8Q((g;("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 20
def result := layer 20 raw offers enormous
theorem broadOK : wideTest 20 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B7
