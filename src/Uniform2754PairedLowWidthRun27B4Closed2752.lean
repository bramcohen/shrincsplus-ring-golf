import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun27B5.result
def raw := trimStage Profile28B7.data 27 9 4 source
def mask : Nat := eval% MaskColumns.decMask "11+/1+9P+U/+8''44/2/)/))11+:''P)+'P++''O8$T$W33.+.9&P;&..&'.&9+1+)+'93.:&8..&'.&S&Q%T%$Q&%&g+8/++'811+9P++')+''$$//)#/))**++''+'8$P*P$Q9$R$'$9''$Q##44/2/8))P:O//)#/))*)552#2#9/8)/)9O)#)*)**P:R*)**##))*S33.9&8V..&&.&8%P$P%Q&P8T%%Q8%%$P%&%&$$&&%O$%((11+)1'+''P'O9++'*+O$$)/)#)**##11''+''$'++'#'$9P8Q''$$P##R(P..&&.&8%X%%&%9O&$P$$P9%8O%$&%%($&&%:(#P(&(%gO$(%((h3.'g.&&Ph.%O.&$.$%$$++$#'($##i.%&$$O$#&$$#(O%$Qh$#%(R(g#i.&&g&%gU&.%$&%%((&&%#&m&i&&%(&(g#Pg((Q(g#R#O"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem broadOK : wideTest 27 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
private theorem f7 : F mask raw 7 1 := by decide +kernel
theorem part7 : test raw offers 7 1 = true := P f7
private theorem f8 : F mask raw 8 1 := by decide +kernel
theorem part8 : test raw offers 8 1 = true := P f8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (M (M (M (f0) f1) f2) f4) f5) f6) f7) f8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B4
