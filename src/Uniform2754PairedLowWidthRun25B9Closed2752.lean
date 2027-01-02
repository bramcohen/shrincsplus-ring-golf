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
def mask : Nat := eval% MaskColumns.decMask "++'.++'7P+R8)''$'$).)#)7**++':$'7*'$7*O$'$8#P*'O#O$O$#8--&'&9P=%$O%%$'7#'$8&:%%P%$&$%$(P8(hP(%$((#%%(($(i'7)''$7P8P$'$*$$($#))*#*#8''$:(P#$((##$$($O#R#$#Q(#;).)#)7**P9P)*#)**#?))**)*7#*7#*#8X#;*#<&:%7V%&%$%7$(&O#%$$(#P:(P(%$((#%%($%(iP#Th(j'7*'$8P$R$'$#$$(##**#;''$9(#$$(#$#8Q(S#;((T&&%:(%:/Q((/(#7P#%jO/%%/#hOh(j//#;/(T>i$%$7(T(($h#$#8((#;h(($(P((#;W#E%&/(%(7O%(P#7(/#;o//O(Qh"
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
