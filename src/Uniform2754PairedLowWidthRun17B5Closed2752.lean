import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B6.result
def raw := stage Profile17B7.data 17 8 5 source
def mask : Nat := eval% MaskColumns.decMask "11+/+9'+;'Q')+'9/82/)8*++'+8'8P)+'8$';$8+T*''$:##.8+..&8O&.R&O'&9%++'*'8$$..&;%.&&'O%%$&&%&%S&%&%%$(O%$%$((#++')':P;$'8)O$8)8#)*8#';$8O$*'$8(P9((#P(P##$$(8#9/82/)9O))R9#))*822##2#9//)9*8))*#)**##P9#R#*#9**#<..&B%&%O%Q%$O&$&%%$P%&8%%Q$&%%$(%;((#&O(%$P%%(9h++')'9$P:$$''$*'$8())*#**#8'8$'$9O$#$$(##'$9(#8$$(#$#R#<&&%&8%8Q%9$%;((#P(%$S9S(%(h%0#(8h%%g(i((m.&$&%8$h%P$h$(%$(##$$(#$#9&g$%$j(#(#9P8Q((#<(#m&%%g(8Q8O#g(#((#8RiP9P00#<((U"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem broadOK : wideTest 17 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B5
