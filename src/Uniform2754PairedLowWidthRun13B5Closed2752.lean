import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B6.result
def raw := trimStage Profile17B7.data 13 8 5 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9'8O')'9$//)#)8**++'9$'$P)P$*''$'$'($#O'$'$$#O$9#9..&+..&8P.&9%&8'O%%$'8*''$8&;%%Q$&%%$(&%:((#&&%$%$P%%(9h++')''$'$';R$*$9#))*#)**##''$'$$($Q#P##$$($($#Q$#$#Q(#<//)2/)8*P;*)8#)*8#22#<):*8P*#**#8)*9#9**##V;&;%&%T8O%90$(P$O$(#P9(%(P$%$((#%%(%((hP8i%(l++')''$8';R$*$8(#*8#*#9''$9((#$8#$#9O(8S#<(#=&&%90%(&%:(%#%%0(0(#8O$#%S0%0S(#(i0(#<V?h$&%$$gOi(h(#$i$$##(#j(($i$(#<(V#x9((#%%08(#8(0#<((T00T("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem broadOK : wideTest 13 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B5
