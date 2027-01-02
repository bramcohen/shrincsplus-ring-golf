import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B7
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun25B8.result
def raw := trimStage Profile28B7.data 25 8 7 source
def mask : Nat := eval% MaskColumns.decMask "+8/+9'P9'Q')+'9//)#/)8*++'++'9P)'9$';$8P$'$8*O$:##.8+..&8O&.R&O'&9%++'*'8$$..&?$P%$O%&8%R$&%%$(Q%$((#++')':P>$*O$8))*#)**##';$8O$#'$8#P9((Q#$((##$$(($#9//)2/)9P)R9#)*922#<//):**))*#)**##P:R#*#9**#S..&<V8%%O%%$O&$&%%$Q9%8O%$&%%$(&%:(8&&%(%(8#%%(Ph++')':P:$$''$#'$9*)*#*#9'8$'$9O$#$((##P9P$$(#$#9O##(Q&&%&8%8P%&%<$%%(8%&%#%(8#%;0((P(%iO((0(#R#(i0(g;&.&$&%8$Oj$$%&$#%$g#$$##$#9&&%$%$$i(#$#9i(Q$$#k(n&%%h$gR0((%%(g(#8Og(iO((%(R##(i0(O;(("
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
private theorem f4 : F mask raw 4 2 := by decide +kernel
theorem part4 : test raw offers 4 2 = true := P f4
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (f0) f1) f2) f4) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B7
