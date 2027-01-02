import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun28B10.result
def raw := trimStage Profile28B9.data 28 9 9 source
def mask : Nat := eval% MaskColumns.decMask "++'.++'7P+R8)'8$).)#)7**++':$'7*'$8O$'Q#P$P#R$*#7--&'&9P=%$O%%$'7#'$8&:%7P$&%%hO%8h(P$%h(#%%$(%((h'7)''$7P8$'$$'$*$8#))*#*#8''$$'$8P#$7##$$($7#R#$#R##(Q).)#)7**.O9O))*#)**#?)7*)*9)*#*#8)U**#W:&:%&%T7O%:(P#%$$(Q:$P(%$$((%%/%O((#O(#%((hQ(j'7*''$7P$'$9'$#$7(#**##*#8''$9(($$(#$#8P($(R##(#8((O:&&%:$V%%((%(#hP#O(hO/%7((Ph%j//#((Q%Ox$&%$7QhP$h#$h7($#;h$(%((O$$##(jV((OC%h(%%((P//%/P(%##(#j(o(7Q((h:O"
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
theorem fits1 : MaskColumns.fitsSlice mask raw 1 2 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 2 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits3 : MaskColumns.fitsSlice mask raw 3 3 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 3 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits3) fits6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B9
