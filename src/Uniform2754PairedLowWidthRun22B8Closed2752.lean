import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun22B9.result
def raw := trimStage Profile28B9.data 22 8 8 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9P'+')'9$//)#)8**++';$P*O$$*''$''$8#P$P#R$#9..&'&:P?'O%%$'8*'$9&;%%Q$&%%$P%9($(P$%g(#%%(($(h'8)''$'$P9R$*$9#))*#**#8''$'$9(P#O(##$$($8#R#$#R#<//)2)8**P:O))*#)**#82#<)8*)*8P*#*#9P8Q**##V;&;%&%T8O%:$(P(%$$(Q;Q(%$((#%%0%O#Q(#%(hOg(i'8*''$8P9R$#$8(#**##*#9''$:(#$$(#$#9P(T##(Q((O;&&%;(S0O%%((%(#8P#T0%8#gOg(i00#<0(T(#o$&%$$l$(($g#$i($#<g$(%(P$$#k$(l(U?i%%((#%&0(%(#8(%##(#Q(nO(Q(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 22
def result := layer 22 raw offers enormous
theorem broadOK : wideTest 22 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B8
