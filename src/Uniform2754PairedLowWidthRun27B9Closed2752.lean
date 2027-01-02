import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun27B10.result
def raw := trimStage Profile28B9.data 27 9 9 source
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P+R9)''$'$)/)#)8**++';$'8*'$8*O$'Q#P$P#R$#9..&'&:P>%$O%%$'8#'$9&;%8O%$&%%$$P9g(P(%g(#%%(($(h'8)''$8P9P$'$*$9#))*#*#9''$;(P#$((##$$($8#R#$#R#<)/)#)8**/O:O))*#)**#@)8*)*:)*#*#9)*T**#<V&;%&%T8O%:$(P#%$$(Q;$P(%$$(#%%0%O(Q(#%((gOg(i'8*''$8P$'$:'$#$$(##**##*#9''$:(($$(#$#9P(T##(Q((O;&&%;$U(%%((%(#(#P#O(gO0%8((Pg0i00#((Tl#o$&$8(Qg$(($g#$g8($#<g$(%((O$$##(iV((OD%g(%%((P0O0P(0##(#i(nO(Q((O;("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem broadOK : wideTest 27 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B9
