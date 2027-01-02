import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun27B9.result
def raw := trimStage Profile28B9.data 27 9 8 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9R')'9$//)#)8**++'<P*P$$';$R$'$8#O$9#8..&+..&8P&.&<'&&%&$'+'*'8$$&=%P$&%%gO%&U$&h(Og%$((#'+')'9$P;O'$*'$8())*#)**##''$'8$8P#'$$(#'$:(R#$((##$$##(#9//)2):P>*#)*9#2#<);*8O*#*8##P9#8**##*#T;&.&D%O%%&%8$P(P$(P&8%8P$%8$(%;(8P(%((gO(9h'+'*'8$$'<Q$#'$$((**##*#9''$$'$<#$((##P(O#Q(#$#R#<&&%%&%9Q=0(O((#O%#%((gP9(8O(#%iP9hP#(i((o$h$$iRg$#%((##$$##(#9&&%$%$h$%##(#9hS((#<q%g$((Q8(8g##(#9(U%%((%(P00l((O;O"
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
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 2 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits2) fits4) fits6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B8
