import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun25B5.result
def raw := trimStage Profile28B7.data 25 8 4 source
def mask : Nat := eval% MaskColumns.decMask "11+/1+9P+R+O/++'844/2/)/))11+:''P)+'9++''Q$T$R'$O#33.+.9&P:&&..&'.&9++')+'9.:&9O&'U:%$TgP%&%%$(+8/+'9P9R')'8$$//)#/*)**++''+'8$P*'$'$O'$'O8(++$$P((''R##44/2/)/))P:O//)#/))*)552#2#9//))/)9P#)*)**P8*9))**P##R#P33.9&8O&O&9..&:%%P$.T;Q%&%&%%&&%&O%$(..&%Q$&&%O$$(#11+)+'9P'R++'*'$'$$)/*#)**##11''+''$$++$#'$$(O''$Q(''$('($##Q$#(O..&&.&&%%V&&%%&%8(..%$P(Q&P8&&%$P((P9((#P(%iO(Ok.'i&PkO%$&$%($'+$#'#$##g&%.g$$g$#&($##..$$&$Pg$#%#(P%(#$#9g&&i%Q9O&&k(P#&((gOg&g((k(gO((%(#Rh9%%##("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 25
def result := layer 25 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(25+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 25 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 1 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 2 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 1 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 1 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits5 : MaskColumns.fitsSlice mask raw 5 1 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 1 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem fits6 : MaskColumns.fitsSlice mask raw 6 1 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 1 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true := by decide +kernel
#print axioms fits7
theorem part7 : test raw offers 7 2 = true :=
  MaskColumns.slice_of_fits fits7 (by decide)
#print axioms part7
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits2) fits4) fits5) fits6) fits7)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B4
