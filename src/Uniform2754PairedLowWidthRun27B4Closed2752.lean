import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun27B5.result
def raw := trimStage Profile28B7.data 27 9 4 source
def mask : Nat := eval% MaskColumns.decMask "11+/1+9P+U/+8''44/2/)/))11+:''P)+'P++''O8$T$W33.+.9&P;&..&'.&9+1+)+'93.:&8..&'.&S&Q%T%$Q&%&g+8/++'811+9P++')+''$$//)#/))**++''+'8$P*P$Q9$R$'$9''$Q##44/2/8))P:O//)#/))*)552#2#9/8)/)9O)#)*)**P:R*)**##))*S33.9&8V..&&.&8%P$P%Q&P8T%%Q8%%$P%&%&$$&&%O$%((11+)1'+''P'O9++'*+O$$)/)#)**##11''+''$'++'#'$9P8Q''$$P##R(P..&&.&8%X%%&%9O&$P$$P9%8O%$&%%($&&%:(#P(&(%gO$(%((h3.'g.&&Ph.%O.&$.$%$$++$#'($##i.%&$$O$#&$$#(O%$Qh$#%(R(g#i.&&g&%gU&.%$&%%((&&%#&m&i&&%(&(g#Pg((Q(g#R#O"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(27+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 27 raw enormous = true :=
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
theorem fits7 : MaskColumns.fitsSlice mask raw 7 1 = true := by decide +kernel
#print axioms fits7
theorem part7 : test raw offers 7 1 = true :=
  MaskColumns.slice_of_fits fits7 (by decide)
#print axioms part7
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem part8 : test raw offers 8 1 = true :=
  MaskColumns.slice_of_fits fits8 (by decide)
#print axioms part8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits2) fits4) fits5) fits6) fits7) fits8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B4
