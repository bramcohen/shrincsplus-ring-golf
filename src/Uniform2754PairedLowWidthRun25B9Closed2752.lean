import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun25B10.result
def raw := trimStage Profile28B9.data 25 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P+R9)''$'$)/)#)8**++';$'8*'$8*O$'$9#P*'O#O$O$#9..&'&:P>%$O%%$'8#'$9&;%%P%$&$%$(P9(gP(%$((#%%(($(h'8)''$8P9P$'$*$$($#))*#*#9''$;(P#$((##$$($O#R#$#Q(#<)/)#)8**P:P)*#)**#@))**)*8#*8#*#9X#<*#=&;%8V%&%$%8$(&O#%$$(#P;(P(%$((#%%($%(hP#Tg(i'8*'$9P$R$'$#$$(##**#<''$:(#$$(#$#9Q(S#<((T&&%;(%;0Q((0(#8P#%iO0%%0#gOg(i00#<0(T?h$%$8(T(($g#$#9((#<g(($(P((#<W#F%&0(%(8O%(P#8(0#<n00O(Qg"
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
theorem fits1 : MaskColumns.fitsSlice mask raw 1 3 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 3 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits4 : MaskColumns.fitsSlice mask raw 4 3 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 3 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true := by decide +kernel
#print axioms fits7
theorem part7 : test raw offers 7 2 = true :=
  MaskColumns.slice_of_fits fits7 (by decide)
#print axioms part7
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits4) fits7)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B9
