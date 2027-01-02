import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B9.result
def raw := trimStage Profile28B9.data 23 8 8 source
def mask : Nat := eval% MaskColumns.decMask "+7.++'7P8P'+')'8$..)#)7**++':$P*P$$''$'7$$#P$'$$#R$*#7--&'-&8P>'O%%$'7*'$8&:%7P$&%%hO%8h(P$%h(#%%i(i'7)''$'$P8R$*$8#))*#*7##''$''$7(P#$7##$$($7#R#$#R#;..)1)7**P:*))*#)*7##1#;)7*)*8O*#*#8P7Q**##V:&:%&%T7O%:(P(&$$(Q:$P(%$$(#%%/%O#Q$(%((hOh(j'7*''$7P8R$#$7(#**##*#8''$9(($$(#$#8P(T##(Q((O:&&%:$U(%%((%(#hP#O(hO/%7((Ph/j//#(#9%Om#p$&%$7lO($h#$h7($##(#8h$(%((O$$##(jV((OCi8((Q/%/P(%##(#j/O:h(7Q((h:("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(23+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 23 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B8
