import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B6.result
def raw := trimStage Profile28B7.data 23 8 5 source
def mask : Nat := eval% MaskColumns.decMask "11+/+:P?/O'8/82/)9+;'+'P)+'9O'<U$+':$8.8+.@&.&O&'.&9++')+'9..&.8&8P'&@%&%.R&%$&:%%g++'/++'8P+R9)''$'$)/)#)8**++'?*O$8O$'U$'$T8((#/82//)8P9P)/)#):22##2#9//))/)<#)*9P9R**)**##Q8#8..&.8&8PB%&%P$O&%Q9%&:%P8O%&%:P%&P$Q8$((++')+'9P'R9*''$8))*#)**##'<$$O$#'$9P<P(O(##$8O(#8&;%&%T8O%;$P$&O$Q<P$P((%%0%8(Q%(%(8#O(9h..&'.&&%%Pn$g$;#$((##i&g$$%%$#%((##P$T(#$#9$$##(Q&;%8P%R%g(g((#%%(#%m8(8g(h#i(9R##(i(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem broadOK : wideTest 23 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B5
