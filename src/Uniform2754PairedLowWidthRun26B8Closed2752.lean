import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun26B9.result
def raw := trimStage Profile28B9.data 26 9 8 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9R')'9$//)#)8**++'<P*P$$';$$*P$'$8#O$9#8..&+..&8P&.&<'&&%&$'8*'8$$&=%P$&%%gO%:R$&g((&%g%$((#'+')'9$'=P$*'$8())*#)**##''$'8$8P#$8(#$;(R#$(#8O##(#9//)2)9*P>*#)*9#2#<);*8O*#*#9P9P**##*#T;&=%S%Q%%&%8$P(P$(P&8%8P$%8((%;((#P(%((gO(9h'+'*'8$$';$Q$#'$$((**##*#9''$$'$<#$(#8P(T##(#T;&&%%&%8$Q=0(O((#O$#%((gO:(8O(#%((gO#(8hPk((o$h$jRg$#%((##$$##(#9h$%$g#$%##(#9g(S((g;(#o%g(8Q8P0%##(#9(Ug((0(P((g;W"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem broadOK : wideTest 26 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 2 := by decide +kernel
theorem part1 : test raw offers 1 2 = true := P f1
private theorem f3 : F mask raw 3 2 := by decide +kernel
theorem part3 : test raw offers 3 2 = true := P f3
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f1) f3) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B8
