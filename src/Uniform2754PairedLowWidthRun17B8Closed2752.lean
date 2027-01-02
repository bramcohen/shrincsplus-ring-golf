import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B9.result
def raw := stage Profile17B9.data 17 8 8 source
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P+'Q9)''$8)/)#))**#';$8P*'$8#O$9#8P*$*P$$##(#9..&'&9$.&:%&%&&%$P$('8#'$8(&&%&8%%$P$&g(#%:gO&%$(%((g%%(8i'8)''$8P9P$'$*$$((#))*#*#9''$9($Q#$(#8$$(9S#(#9((#<//)#))*8/):P))*#)**#@))**)**O**##*#9ZD&;%%$O%S%8$%%((#&&%#%$Q%:P%8(%((gO(9hP#(i((l'8*'$9O$$Q($O#$((##**#<''$9(O$$##(#9V((OD%;($U(P(9#8P#(iP9Rl(#=w&&%$%$$(iPh$g#(#9((#<jQ((g;VH%%((%(T8P((#<X"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem broadOK : wideTest 17 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B8
