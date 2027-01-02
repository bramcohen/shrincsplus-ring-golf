import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B5.result
def raw := trimStage Profile28B7.data 19 8 4 source
def mask : Nat := eval% MaskColumns.decMask "00+.+8'P9''++')+'8.7#.)8++'++'8P)P$$P8$$#P$'$'**''$P$##22-+--&7-:R&'&8%++'*+''$$--&:%P'Ph&&%&&%%$(-&&$&$%((&&%$%j++')+'7$P'R'O)''$7..)#)**##++'8$7+''*'$$((''$8(##P('($Q(($#8.71.)8P)T)#)*)**11##1#8..)9**))*#)**##P*U#*#8O#S--&&-&8Q9%&9%7$--&$P$O&9%%$&&%$&%%((P8((#P$%($h&%((%j+0')+''$'++''Q$'O*'$$($))*#)#*##++'7$8''$#'($##P7((Q(#$#8$$#S--&8%7-&%O%8&O8/(#P(%($hP8/(Q(%((h%%((/(#R#%jOh(m$-%&$$P%iOh$(&($##''(#$#8-i&$$Oh(#%#8&i$Qh##(Q$$O:&h%&%%((&&%U((%#8P#U(%(P%%##(jZ:(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(19+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 19 raw enormous = true :=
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
theorem fits6 : MaskColumns.fitsSlice mask raw 6 2 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 2 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem part8 : test raw offers 8 1 = true :=
  MaskColumns.slice_of_fits fits8 (by decide)
#print axioms part8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits2) fits4) fits6) fits8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B4
