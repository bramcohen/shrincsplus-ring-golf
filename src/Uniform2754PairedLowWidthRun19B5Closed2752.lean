import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B6.result
def raw := trimStage Profile28B7.data 19 8 5 source
def mask : Nat := eval% MaskColumns.decMask "11+/+:1+<'++'/O'8/82/)9+;'8O')+'Q':$'$++Q'$$':$8#.8+..&.&P9&8O&'&:++')'9$..&<P'P%$&;%R%&%%gO%8i++')':P?)O$8)8#)*8#';$'$P*'$9O$9($#S$(#$:(#8/82/)9P)R)/)#)8**22##2#9//):**))*#)*8#P*U#**#8*8O#9..&<V<%8P$&%8$P9O%P%&%8$&%:($(&&%$%$$(#%%$O(h++')':P?*'$9))*#**#8';$8O$#$8(#P9(##$8#$#9O(#(Q&;%8O%S<($(&&%(P(#%;0%(P(%(8#O(00(#8P#(i%(#<..&$i$g&%&%P%&%(%$((#$$(#$#9&&i(8g(#$#9P9P$$#k(m&&%%&%8(S(8%%(g(#8P#(iO00%(R##(i0(O;(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem broadOK : wideTest 19 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 := by decide +kernel
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 2 := by decide +kernel
theorem part4 : test raw offers 4 2 = true := P f4
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (f0) f1) f2) f4) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B5
