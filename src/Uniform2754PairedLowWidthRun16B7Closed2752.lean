import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B7
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B8.result
def raw := trimStage Profile17B7.data 16 8 7 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+R'O)''$'$//)#)8**++'9$'$+''*'$8#''$'$$(R:#O$$*$#9..&'&:P;%&8'O%%$'8*'$8(&;%%$O%$&h(&%9g(#&&%(%((g%%(8i'8)''$'$P9$8O$*$$($#))*#**#8''$9($Q#$((##$$($((#R#(#Q(#<//)2)8**P:O))*#)**#82#<)8*)*8P*#*#9)*T**#<*#=&;%%$X%9($#P(%$$(Q9($O%%(%((g%%(9hP#(i0(l'8*''$8P$'$R$#$$(##**##*#9''$9(O$$(#$#9Q(R(#<(#=&&%90%(%;((#O((0(#8P#$iP00(S#(i((#<V?h$g$((R$h$g#$#9($#<h9P((#<VH%g(%(Q%((0Q((#<V0("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem broadOK : wideTest 16 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 3 := by decide +kernel
theorem part1 : test raw offers 1 3 = true := P f1
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f1) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B7
