import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun25B5.result
def raw := trimStage Profile28B7.data 25 8 4 source
def mask : Nat := eval% MaskColumns.decMask "11+/1+9P+R+O/++'844/2/)/))11+:''P)+'9++''Q$T$R'$O#33.+.9&P:&&..&'.&9++')+'9.:&9O&'U:%$TgP%&%%$(+8/+'9P9R')'8$$//)#/*)**++''+'8$P*'$'$O'$'O8(++$$P((''R##44/2/)/))P:O//)#/))*)552#2#9//))/)9P#)*)**P8*9))**P##R#P33.9&8O&O&9..&:%%P$.T;Q%&%&%%&&%&O%$(..&%Q$&&%O$$(#11+)+'9P'R++'*'$'$$)/*#)**##11''+''$$++$#'$$(O''$Q(''$('($##Q$#(O..&&.&&%%V&&%%&%8(..%$P(Q&P8&&%$P((P9((#P(%iO(Ok.'i&PkO%$&$%($'+$#'#$##g&%.g$$g$#&($##..$$&$Pg$#%#(P%(#$#9g&&i%Q9O&&k(P#&((gOg&g((k(gO((%(#Rh9%%##("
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B4
