import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B7
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B8.result
def raw := trimStage Profile28B7.data 24 8 7 source
def mask : Nat := eval% MaskColumns.decMask "+8/+9'P9'Q')'://)#/)8*++'++'9P)'8$$';$R$'$8#O$:##.8+..&8O&.R9'&9%'+'*'8$$..&;%&8$O%%$O%&&%%gP$&$O(Q%$((#++')'9$P>$*'$9))*#)**##';$8O$#'$$(#P9(R#$((##$$(#(#9//)2/)9P)R9#)*922#</):*8))*#)**##P9#P**#*#9**#<..&G%%&%8$P$P$Q&8%8P$&%%$(&%:((#P(%((g%%(9h++')'9$P:$$''$#'$8(*)*#*#9'8$'$9O$#$((##'$9Q$$(#$#9O#<&&%&8%8P?$O((#P#%(S9O(P#%iO(9#R#(i((m.&$&%%$$iR%&$#%((##$$##(#9&&%$%$j(#(#9V$(#<o&%%i(S(8%%(#0(#8OlO((%(P00#k((O;O"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem broadOK : wideTest 24 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B7
