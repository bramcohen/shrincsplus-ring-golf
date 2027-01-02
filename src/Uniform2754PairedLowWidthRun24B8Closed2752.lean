import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B9.result
def raw := trimStage Profile28B9.data 24 8 8 source
def mask : Nat := eval% MaskColumns.decMask "+7.++'7P8P'+')'8$..)#)7**++':$P*P$$''$'7$$#O'$'$$*P$8#7--&'-&8P>'O%%$'7*''$7&:%&%P$&%%hO%8h(P$%h(#%%h%((h'7)''$'$P8R$*$8#))*#)**##''$'7$7P#$7##$:#R#$#R##(Q..)1)8*P:*))*#)*7##1#;)7*)*8O*#*#8P7Q**##V:&:%&%X%:(P(&$%$Q:$P(%$$((%:((#O$(%((hO(7j'+'*'7$$':$Q$#$7(#**##*#8''$$'$7($$(#$#8P($(R##(#Q(O:&&%:$V%%/(%$(hO(#%((hO/%7((Ph%(i%/#((#Sl(q$&h$m$7h(#$((##$$##(#8h$$%((O$$##(#8V((OCi8(7U#/%##(#8(/o(8P((h:O"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(24+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 24 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B8
