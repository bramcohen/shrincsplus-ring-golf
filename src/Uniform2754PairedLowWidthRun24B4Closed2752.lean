import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B5.result
def raw := trimStage Profile28B7.data 24 8 4 source
def mask : Nat := eval% MaskColumns.decMask "11+/1+9P+R+O/++'844/2/)/))11+:''+8)+'9O''Q$T$R'$$*#33.+.9&P:&&..&'.&9++')+'9..&..&9P'P%Q:%$P%&%&g.&%O$%((++'/+'9P+U)'8$$//)#)*)**++';$P*'$'$$''$'O8#P$P#R$(P44/2/)/))P8Q//)#O)**55##2#9//))/))*)P#)*O*P8**##))**W#933&..&9V..&:%%P$.O$$P:%%P%&%P&&%&O%$(P%P(S$$g11+)+'9O''R++'*'$'$$))*#)**##++''+''$$''$#'$$((P$Q#P('($#R$#(O..&&.&&%%Q9O&&%%&%%$(&.%(P((.O&P%(&&%$&$%gP8$(##P(%(P%%(O#9g.'nT%$&$%($''$#'#$##g&%.g$$g$#%($##P$Oj(#%#j##$k&&n9O&&%(&($##OgO(Qg&g((O(g#(i((O9k9i("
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
private theorem f4 : F mask raw 4 1 := by decide +kernel
theorem part4 : test raw offers 4 1 = true := P f4
private theorem f5 : F mask raw 5 2 := by decide +kernel
theorem part5 : test raw offers 5 2 = true := P f5
private theorem f7 : F mask raw 7 2 := by decide +kernel
theorem part7 : test raw offers 7 2 = true := P f7
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (M (f0) f1) f2) f4) f5) f7)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B4
