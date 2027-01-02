import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun12B6.result
def raw := trimStage Profile17B7.data 12 8 5 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9'8O')''$'$//)#)8**++'9$'$P)P$#''$'$$(R$'$$#O$9#9..&+&.&8P;%&8'O%%$'8*''$$(&;%%$P$&%%$(&%:#(#&&%$%$(g%%(8i++')''$'$';$8O$*$$($#))*#)**##''$'$$($Q#P##$$($((#R#$#Q(#<//)2)9*P:**)8#)*8#22#<):*8P*#*#9)*9Q**#<*#=&;%&$T%P%9($#P$%$$(O%:($Q(%$(g%%($((hP#(i0(l'8)''$8P8$R$#$$(##*8#*#9''$9(O$$(#$#9P8R(#<(#=&&%90%(%;((#O((0(#8P#%T0(T#(i(#=(m?h$g$$Q8$k#$i$$#<h9P((#<VH%g8(Q%(9P((#<V0U("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem broadOK : wideTest 12 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B5
