import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B6.result
def raw := trimStage Profile17B7.data 15 8 5 source
def mask : Nat := eval% MaskColumns.decMask "0++.++'+'+:R')'8$..)#.)7*++'+'8$P)P$$':$$#P$'$R$8#7-7+--&7O&-&Q8'&&%&$++'*'7$$&:%&Q$PhO%&%%($(P$%h(#&%h%(i++')'8$P8$O''$*P$()7#)**##''$'7$$(P*'$$(#$:#7'O($(P$$##(#8..)1.)8P)R8#)*811#;):*7O*#*7##P8i)**#*#8**h:--&8%&%&:R%:(P$&O$Q&%8Q$O$(#%%/%7#Q%(%(iO(7j++')'7$$':$Q$*'$$(#))*#*#8''$:#$7#$(#7P(T(#(#Q(#;&&%&%&%%$P8/%(%%/P#hO%#%((hO/%7#(P(#/j//#(#9%O;(#o&$&%%$m$$i$#%((##$$##(#8h$$%(Q$##(#Q(O:(U>h%8((S/#O/%##(#8//o#(R(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(15+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 15 raw enormous = true :=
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
theorem fits3 : MaskColumns.fitsSlice mask raw 3 2 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 2 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits3) fits5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B5
