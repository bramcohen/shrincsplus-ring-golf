import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B7
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B8.result
def raw := trimStage Profile28B7.data 23 8 7 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9R')'9$//)#/)8*++''+'9P)'8$$';$R$'$8#O$9#8.8+..&8O&.R9'&&%&%'+'*'8$$..&;%&8$O%gO%&&%O(P$&hO%g%$((#++')'9$P;$''$*'$9))*#)**##';$8O$#'$$(#'$:(P'$#$((##$$##(#9//)2/)9P)R9#)*922#<);*8O*#*8##P9#P**#*#9**g;..&D%O%%&%8$P$P$(P&8%8P$%8((%;((#&O(%((g%%(9h++')'8$$'O:P'$#'$8(*)*#*#9''$$'$:O#$((##$:(#Q(#$#R#<&&%&8%8P?$O((#P#%((gP9(8O(#%iP9hP#(i((m.&$&%%$$iRg$#%((##$$##(#9&&%$%$g#i(#9V((#<(#m&%%g$((Q8(8g(#(#9OlO((0(P00#k((O;("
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
private theorem f4 : F mask raw 4 2 := by decide +kernel
theorem part4 : test raw offers 4 2 = true := P f4
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (f0) f1) f2) f4) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B7
