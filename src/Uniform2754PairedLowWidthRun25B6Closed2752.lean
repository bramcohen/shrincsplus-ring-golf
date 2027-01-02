import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B6
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun25B7.result
def raw := trimStage Profile28B7.data 25 8 6 source
def mask : Nat := eval% MaskColumns.decMask "11+/+:P>')O'8//)#/)9+;'8O')+'S<T$$':$8*.8+.@&Q&'&:++'*+'9..&<P'R<%&%P%&%8$O%9g(++')++'8P'R9)''$'$)8#)*9'A*'$9O$<T(#$:(#8/82/)9P)R)/)#)8**22##2#9//)>*#)*9O)*T*#*8##*8O#9..&&..&8QA%&%P$P%$P9%&:%&%9O%;$P$P((%8O$((#++')+'9P?*'$9))*#*8##';$8O$#$8((P;($8#$((##O(O#9&;%&%T9&%;$&O(P((P?(O(8O0%8#(#O(#%(#8%0##(i..&$g&%&Pn(%$;(#$#9i&g$$g(#$((##P(S$##(#9((O;&8%g%8Vg(g(8#%%gOl8(8i(#9O#S(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 25
def result := layer 25 raw offers enormous
theorem broadOK : wideTest 25 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B6
