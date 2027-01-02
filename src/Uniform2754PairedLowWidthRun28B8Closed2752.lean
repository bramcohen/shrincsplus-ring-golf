import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun28B9.result
def raw := trimStage Profile28B9.data 28 9 8 source
def mask : Nat := eval% MaskColumns.decMask "+7.++'+'P8'7O')'8$..)#)7**++';P*P$$':$R$'$7#O$9##--&+--&7P-R8'&8%'+'*'7$$--&>$&%7$O%&U$&$%$(Q%$((#'+')'8$P=$*'$8))*#)**##':$7O$#'$$(#P8(R#$((##$$(#(#8..)1.)8P)R7*#)*8#1#;):*7O*#*7##P8#7**##*#T:&-&F%%&%7$P(P$Q&7%7P$&%%$(%:(7&O(%(7#%%(($(i'+'*'7$$P9P'$#'$7(**##*#8''$$'$;#$((##P7S(#$#8O##(Q&&%%&%8Q=$O(7P#%((hP8/((O/#%jO((/(#R#(j((h:&-%$i$$jRh$#%((##$$##(#8&&%$%$(j(#(#8V((#;p&%%i((S/Oh(#((#7/%m%%((%(P//#l((O:O"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 28
def result := layer 28 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(28+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 28 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B8
