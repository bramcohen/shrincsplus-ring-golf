import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B6
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B7.result
def raw := trimStage Profile17B7.data 15 8 6 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9'8O')'9$//)#)8**++';$P*O$$*''$'$P#P$'$$#O$9#9..&+..&8P?'O%%$'8*''$8&;%%Q$&%%$(O%9((#P$%$P%%(9h++')''$'$';R$*$9#))*#)**##''$'$9(P#O(##$$($($#R#$#Q(#<//)2/)8*P;*)8#)*8#22#<):*8P*#*#9)*9Q**#<*#=&;%&%T8O%90%(P(%$$(#P90%(P(%$((#%%(%((hP#(i%(l'+')''$8';R$#$8(#**##*#9''$9((#$$(#$#9P8S#<(#=&&%;(&%:0O%%((0(#8P#%S0%0Sg(i0(#<(U?h$&%$$gO9$(i#$i$$#<g(($i$(#<(V#x9((#%%00%(#8(0#<((T00T("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem broadOK : wideTest 15 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B6
