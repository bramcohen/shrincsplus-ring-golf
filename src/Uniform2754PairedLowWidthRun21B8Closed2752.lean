import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B9.result
def raw := trimStage Profile28B9.data 21 8 8 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+R'O)''$'$//)#)8**++';$+''*O$$*''$'$9#P$'O#O$9#9..&'&:P?'O%%$'8*'$9&;%%Q$&%%$(O%9(gP$%$((#%%(($(h'8)''$'$P9$8O$*$$($#))*#**#8''$;(P#O(##$$($$(#R#$#R#<//)2)8**P:O))*#)**#@)8*)*8P*#*#9)*T**#<V&;%&%T8O%:$(P(%$$(#P;(P(%$((#%%($0(hP#%R0l'8*''$8P$'$:'$#$$(##**##*#9''$:(#$$(#$#9P8S#<((T&&%;(&%:0O%%((0(#8P#%S0%0OgOg(i00#<0(T?h$&%$$gPg$(($g#$i($#<g(($g8$(#<(V#x(%$((#%%0O(#8(0##(#Q(m0O(Q(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem broadOK : wideTest 21 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B8
