import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun25B10.result
def raw := trimStage Profile28B9.data 25 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P+R9)''$'$)/)#)8**++';$'8*'$8*O$'$9#P*'O#O$O$#9..&'&:P>%$O%%$'8#'$9&;%%P%$&$%$(P9(gP(%$((#%%(($(h'8)''$8P9P$'$*$$($#))*#*#9''$;(P#$((##$$($O#R#$#Q(#<)/)#)8**P:P)*#)**#@))**)*8#*8#*#9X#<*#=&;%8V%&%$%8$(&O#%$$(#P;(P(%$((#%%($%(hP#Tg(i'8*'$9P$R$'$#$$(##**#<''$:(#$$(#$#9Q(S#<((T&&%;(%;0Q((0(#8P#%iO0%%0#gOg(i00#<0(T?h$%$8(T(($g#$#9((#<g(($(P((#<W#F%&0(%(8O%(P#8(0#<n00O(Qg"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 25
def result := layer 25 raw offers enormous
theorem broadOK : wideTest 25 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 3 := by decide +kernel
theorem part1 : test raw offers 1 3 = true := P f1
private theorem f4 : F mask raw 4 3 := by decide +kernel
theorem part4 : test raw offers 4 3 = true := P f4
private theorem f7 : F mask raw 7 2 := by decide +kernel
theorem part7 : test raw offers 7 2 = true := P f7
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f1) f4) f7)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B9
