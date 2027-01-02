import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun25B6.result
def raw := trimStage Profile28B7.data 25 8 5 source
def mask : Nat := eval% MaskColumns.decMask "11+/+:P?/O'+'/82/8))+;'+'P)+'9O'+'T'+U:$.8+.E&'.&9++')+'9..&.8&8P'.&B..S%&;%%$++'/++'8P+R'O)'9$)/)#)8**++'?*P$$P9$R$'$R$;(/82//)8P9R)#):28#2#9//))/)<#)8**P9*Q**)*T9##..&.8&8V@.&$Q%&A%P%%O%&8%Q&%&%8$O%:$(++')+'9P'R9*'8$$))*#)*9++'>$#'$9P$U($8(($;(##..&B%Q%<P$&P$P&8O%P;$%;(8P(%$R(O(k'.iP&P%i$&g$8'$#$$(##h%&%8$%%$#%$(8h$T(#$((##Q(#9&<%&<%O%g(%%(8%8#%(8l00h(g((##P(0(#R#(#90("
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
private theorem f5 : F mask raw 5 1 := by decide +kernel
theorem part5 : test raw offers 5 1 = true := P f5
private theorem f6 : F mask raw 6 1 := by decide +kernel
theorem part6 : test raw offers 6 1 = true := P f6
private theorem f7 : F mask raw 7 2 := by decide +kernel
theorem part7 : test raw offers 7 2 = true := P f7
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (M (M (f0) f1) f2) f4) f5) f6) f7)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B5
