import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun20B6.result
def raw := trimStage Profile28B7.data 20 8 5 source
def mask : Nat := eval% MaskColumns.decMask "11+/+:P>'/O'8/82/)9+;'8O')+'S9$'$S'$$':$8#.8+..&.&P9&8O&'&:++')+'9..&<P'Q%&;%%$P%&%%gO%9g(++'/++'8P?)O$8)8#)*9';$'$P*'$9O$;(T(#$:(#8/82/)9P)R)/)#)8**22##2#9//);*)8#)*9P*Q#O*#*8#O*P#9..&<V<%8P$Q$P9O%P%&%8$O%90%(P$O%((%8O$((#++')+'9P?*'$9))*#*8##';$8O$#$8(#P9(O$8#$(#8O(#(#9&;%8O%S<0%(&&%(O%(O%:0%(%8(%$(gO0%0(#8O(#%R0#k..&$i$P%&%P%&%(%$$(($$(#$#9&&i$(h(#$(#8P(S$##(#9((O;&8%&%hO%R(%%(g(#8P#0iO00%(Rg(#900#<(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 20
def result := layer 20 raw offers enormous
theorem broadOK : wideTest 20 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 := by decide +kernel
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 1 := by decide +kernel
theorem part4 : test raw offers 4 1 = true := P f4
private theorem f5 : F mask raw 5 2 := by decide +kernel
theorem part5 : test raw offers 5 2 = true := P f5
private theorem f7 : F mask raw 7 2 := by decide +kernel
theorem part7 : test raw offers 7 2 = true := P f7
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (M (f0) f1) f2) f4) f5) f7)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B5
