import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B6
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B7.result
def raw := trimStage Profile28B7.data 19 8 6 source
def mask : Nat := eval% MaskColumns.decMask "+8/+9'P9'Q')'://)#/)8*++'+'+'8P)'9$';$8P$'$8#O$9#8.8+..&8O&.R9'&9%++'*'8$$.&:%&%&8$P%$O%&%8gP$&h(&%g%$((#++')':P>$*O$8))*#)*8#';$8O$*'$8#'$:#(Q($((##$$##(#9//)2/)9P)R9#))*822#<);*8O*#*8##P9#P**#*#9**g;..&B%Q%%P%$P$&%%$Q&8%8P$%8$(%;((#P(%((gO(8i++')'9$P:$$''$*'$8(*)*#*#9''$$'$<#$((##P8(#Q(#(#Q(#<&&%&8%8PB((#P#%(S9O(O(#%(#8%0#(8Q%#k(n.&$&%8$iP$$g$#%$(##$$##(#9h$%$gPg(#iU((gD&&%%g$$(Q8(8g(#((#80%n(9P0(#<(("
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B6
